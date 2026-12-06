// Rubik's cube solver: a two-phase solver written from scratch for this bounty.
//
// Idea in one paragraph. A scrambled cube is split, in Kociemba's sense, into
// two stages. Stage one turns the cube until every edge is oriented, every
// corner is oriented, and the four middle-slice edges sit in the middle slice
// (the G1 subgroup). Stage two then solves what is left using only turns of
// the up/down faces and half turns of the other faces, which keep the cube
// inside G1. Both stages are searched by iterative deepening (IDA*) guided by
// pruning tables: combined tables for (twist, slice) and (flip, slice) in
// stage one, and for (corner perm, slice perm) and (edge perm, slice perm)
// in stage two. The search counts nodes, never the clock, so two runs give
// byte-identical output. Every table is built at start-up from the cube's
// geometry below, nothing is read from disk except the cubes themselves, and
// the program spends a fixed node budget per cube, split between the cube and
// its inverse (the inverse often has a much shorter two-phase solution).
//
// Cube model. Faces are U R F D L B, in that order. Corners are numbered
// URF UFL ULB UBR DFR DLF DBL DRB (0..7); edges UR UF UL UB DR DF DL DB
// FR FL BL BR (0..11). A cubie state is four arrays: cp, co, ep, eo.
// co[i] is 0, 1 or 2: how far the corner cubie at position i is twisted away
// from having its up/down sticker on an up/down face, counting round the
// corner in the order its three facelets are listed below. eo[i] is 0 or 1:
// whether the edge cubie at position i has its primary sticker (up/down for
// the eight up/down edges, front/back for the four slice edges) on its
// primary face. A move is a face (0..5) and a power (0 quarter, 1 half,
// 2 counter-quarter); the move list is indexed face*3+power, 18 moves.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const FACES = 'URFDLB';
const MOVE_NAMES = [];
for (let f = 0; f < 6; f++) for (const p of ['', '2', "'"]) MOVE_NAMES.push(FACES[f] + p);

// The three facelets of each corner position, in the order used for co:
// first the up/down facelet, then the other two round the corner.
const CORNER_FACELET = [
  [8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11],
  [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51],
];
// The two facelets of each edge position: first the primary facelet
// (up/down for edges 0..7, front/back for edges 8..11), then the other.
const EDGE_FACELET = [
  [5, 10], [7, 19], [3, 37], [1, 46], [32, 16], [28, 25],
  [30, 43], [34, 52], [23, 12], [21, 41], [50, 39], [48, 14],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];
const FACE_NORMAL = [[0, 0, 1], [1, 0, 0], [0, -1, 0], [0, 0, -1], [-1, 0, 0], [0, 1, 0]];

// Positions of the corners and edges in space, x east, y north (back),
// z up. These are the coordinates the face turns below rotate.
const CORNER_POS = [[1, -1, 1], [-1, -1, 1], [-1, 1, 1], [1, 1, 1], [1, -1, -1], [-1, -1, -1], [-1, 1, -1], [1, 1, -1]];
const EDGE_POS = [[1, 0, 1], [0, -1, 1], [-1, 0, 1], [0, 1, 1], [1, 0, -1], [0, -1, -1], [-1, 0, -1], [0, 1, -1], [1, -1, 0], [-1, -1, 0], [-1, 1, 0], [1, 1, 0]];

function faceletNormal(i) { return FACE_NORMAL[(i / 9) | 0]; }
function findPos(list, p) {
  for (let i = 0; i < list.length; i++) if (list[i][0] === p[0] && list[i][1] === p[1] && list[i][2] === p[2]) return i;
  return -1;
}
// Rotate a vector by +-90 degrees about one axis (right-handed, x east,
// y north, z up). Quarter turns are these rotations.
function rotVec(v, axis, deg) {
  const x = v[0], y = v[1], z = v[2];
  if (axis === 0) return deg < 0 ? [x, z, -y] : [x, -z, y];      // about x
  if (axis === 1) return deg < 0 ? [-z, y, x] : [z, y, -x];      // about y
  return deg < 0 ? [y, -x, z] : [-y, x, z];                      // about z
}

// The six face turns, clockwise as seen looking at the face: U is -90 about
// z, D is +90 about z, R -90 about x, L +90 about x, F +90 about y (its
// outward normal is -y, so clockwise is -90 about -y), B -90 about y.
// A base turn is stored in the "new[to] = old[from]" form: cp[to] is the
// index of the position the cubie now at `to` came from, and co[to] / eo[to]
// is how much that cubie twisted / flipped on the way there. Deriving the
// turns from the geometry, rather than writing the numbers out, keeps the
// tables honest: a quarter turn moves only the cubies on its face layer,
// rotates their primary sticker, and the twist/flip is read off which
// facelet of the destination position that sticker lands on.
const FACE_AXIS = [2, 0, 1, 2, 0, 1];
const FACE_DEG = [-90, -90, 90, 90, 90, -90];
const FACE_LAYER = [
  (p) => p[2] === 1, (p) => p[0] === 1, (p) => p[1] === -1,
  (p) => p[2] === -1, (p) => p[0] === -1, (p) => p[1] === 1,
];
const BASE = [];
for (let f = 0; f < 6; f++) {
  const axis = FACE_AXIS[f], deg = FACE_DEG[f], onLayer = FACE_LAYER[f];
  const destC = CORNER_POS.map((p) => onLayer(p) ? findPos(CORNER_POS, rotVec(p, axis, deg)) : CORNER_POS.indexOf(p));
  const destE = EDGE_POS.map((p) => onLayer(p) ? findPos(EDGE_POS, rotVec(p, axis, deg)) : EDGE_POS.indexOf(p));
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let to = 0; to < 8; to++) {
    const from = destC.indexOf(to);
    cp[to] = from;
    const prim = [0, 0, CORNER_POS[from][2] > 0 ? 1 : -1];
    const turned = onLayer(CORNER_POS[from]) ? rotVec(prim, axis, deg) : prim;
    let idx = 0;
    for (let n = 0; n < 3; n++) {
      const fn = faceletNormal(CORNER_FACELET[to][n]);
      if (fn[0] === turned[0] && fn[1] === turned[1] && fn[2] === turned[2]) idx = n;
    }
    co[to] = idx;
  }
  for (let to = 0; to < 12; to++) {
    const from = destE.indexOf(to);
    ep[to] = from;
    const prim = faceletNormal(EDGE_FACELET[from][0]);
    const turned = onLayer(EDGE_POS[from]) ? rotVec(prim, axis, deg) : prim;
    let idx = 0;
    for (let n = 0; n < 2; n++) {
      const fn = faceletNormal(EDGE_FACELET[to][n]);
      if (fn[0] === turned[0] && fn[1] === turned[1] && fn[2] === turned[2]) idx = n;
    }
    eo[to] = idx;
  }
  BASE.push({ cp, co, ep, eo });
}

// Apply one quarter turn of face f to a cubie state, in place, and return it.
// `m` is the base-turn object above; the caller repeats it for half turns.
function applyBase(cp, co, ep, eo, m) {
  const ncp = new Array(8), nco = new Array(8), nep = new Array(12), neo = new Array(12);
  for (let to = 0; to < 8; to++) { const from = m.cp[to]; ncp[to] = cp[from]; nco[to] = (co[from] + m.co[to]) % 3; }
  for (let to = 0; to < 12; to++) { const from = m.ep[to]; nep[to] = ep[from]; neo[to] = (eo[from] + m.eo[to]) % 2; }
  for (let i = 0; i < 8; i++) { cp[i] = ncp[i]; co[i] = nco[i]; }
  for (let i = 0; i < 12; i++) { ep[i] = nep[i]; eo[i] = neo[i]; }
}
// Apply move number m (face*3+power) to a cubie state, in place.
function applyMove(cp, co, ep, eo, m) {
  const base = BASE[(m / 3) | 0];
  const reps = (m % 3) + 1;
  for (let k = 0; k < reps; k++) applyBase(cp, co, ep, eo, base);
}
function solved(cp, co, ep, eo) {
  for (let i = 0; i < 8; i++) if (cp[i] !== i || co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (ep[i] !== i || eo[i] !== 0) return false;
  return true;
}

// Parse a 54-letter facelet string into a cubie state, or null if it names
// no cube. The centre of each face must name that face, corners are found
// by where their up/down colour sits, edges by their two colours.
function fromFacelets(s) {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  const seenC = new Set(), seenE = new Set();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const c1 = s[CORNER_FACELET[i][(ori + 1) % 3]];
    const c2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
    const j = CORNER_COLOR.findIndex((cc) => cc[0] === s[CORNER_FACELET[i][ori]] && cc[1] === c1 && cc[2] === c2);
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j); cp[i] = j; co[i] = ori;
  }
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]], b = s[EDGE_FACELET[i][1]];
    let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b);
    let o = 0;
    if (j < 0) { j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a); o = 1; }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j); ep[i] = j; eo[i] = o;
  }
  return { cp, co, ep, eo };
}
function invertCube(c) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) { cp[c.cp[i]] = i; co[c.cp[i]] = (3 - c.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { ep[c.ep[i]] = i; eo[c.ep[i]] = c.eo[i]; }
  return { cp, co, ep, eo };
}
function invertMoves(moves) {
  const out = [];
  for (let i = moves.length - 1; i >= 0; i--) {
    const m = moves[i], face = (m / 3) | 0, power = m % 3;
    out.push(face * 3 + (power === 1 ? 1 : power === 0 ? 2 : 0));
  }
  return out;
}

// ------------------------------------------------------------------
// Coordinates: small numbers that summarise a cubie state, with move
// tables (what a move does to each coordinate) and pruning tables
// (how many moves it takes, at least, to bring a coordinate home).
// ------------------------------------------------------------------

function cnk(n, k) {
  if (k < 0 || k > n) return 0;
  if (k > n - k) k = n - k;
  let s = 1;
  for (let i = 0; i < k; i++) s = (s * (n - i)) / (i + 1);
  return Math.round(s);
}
function fact(n) { let r = 1; for (let i = 2; i <= n; i++) r *= i; return r; }

// Factorial (Lehmer) code of a permutation array.
function permEncode(a) {
  const n = a.length;
  let v = 0;
  for (let i = 0; i < n; i++) {
    let smaller = 0;
    for (let j = i + 1; j < n; j++) if (a[j] < a[i]) smaller++;
    v = v * (n - i) + smaller;
  }
  return v;
}
function permDecode(idx, n, out) {
  const rest = [];
  for (let i = 0; i < n; i++) rest.push(i);
  for (let i = 0; i < n; i++) {
    const f = fact(n - 1 - i);
    const q = (idx / f) | 0;
    idx -= q * f;
    out[i] = rest[q];
    rest.splice(q, 1);
  }
  return out;
}

function twistEncode(co) { let v = 0; for (let i = 0; i < 7; i++) v = 3 * v + co[i]; return v; }
function twistDecode(idx, co) {
  let sum = 0;
  for (let i = 6; i >= 0; i--) { co[i] = idx % 3; sum += co[i]; idx = (idx / 3) | 0; }
  co[7] = (3 - (sum % 3)) % 3;
  return co;
}
function flipEncode(eo) { let v = 0; for (let i = 0; i < 11; i++) v = 2 * v + eo[i]; return v; }
function flipDecode(idx, eo) {
  let sum = 0;
  for (let i = 10; i >= 0; i--) { eo[i] = idx % 2; sum += eo[i]; idx = (idx / 2) | 0; }
  eo[11] = (2 - (sum % 2)) % 2;
  return eo;
}
// Slice coordinate: the rank of the eight up/down edge positions among the
// twelve positions, as a combination. Solved (up/down edges on 0..7) is 0.
function sliceEncode(ep) {
  const pos = [];
  for (let i = 0; i < 12; i++) if (ep[i] < 8) pos.push(i);
  let v = 0;
  for (let i = 0; i < 8; i++) v += cnk(pos[i], i + 1);
  return v;
}
function sliceDecode(idx, ep) {
  const pos = new Array(8);
  for (let i = 7; i >= 0; i--) {
    let p = i;
    while (p + 1 <= 11 && cnk(p + 1, i + 1) <= idx) p++;
    pos[i] = p;
    idx -= cnk(p, i + 1);
  }
  const used = new Array(12).fill(false);
  for (let i = 0; i < 8; i++) { ep[pos[i]] = i; used[pos[i]] = true; }
  let s = 8;
  for (let i = 0; i < 12; i++) if (!used[i]) ep[i] = s++;
  return ep;
}
function cpEncode(cp) { return permEncode(cp); }
function epUDEncode(ep) { return permEncode(ep.slice(0, 8)); }
function slicePermEncode(ep) { return permEncode(ep.slice(8, 12).map((v) => v - 8)); }

const N_TWIST = 2187, N_FLIP = 2048, N_SLICE = 495, N_CP = 40320, N_SLICE_PERM = 24;
// Phase two moves: U U2 U' R2 F2 D D2 D' L2 B2.
const MOVES2 = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16];
const IN_MOVES2 = new Uint8Array(18);
for (const m of MOVES2) IN_MOVES2[m] = 1;

let T = null;
function freshCubie() {
  return { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] };
}
function buildTables() {
  if (T) return T;
  const twistMove = new Int32Array(N_TWIST * 18);
  const flipMove = new Int32Array(N_FLIP * 18);
  const sliceMove = new Int32Array(N_SLICE * 18);
  const cpMove = new Int32Array(N_CP * 18);
  const epUDMove = new Int32Array(N_CP * 10);
  const slicePermMove = new Int32Array(N_SLICE_PERM * 10);
  // Move tables, built by decoding a coordinate, turning the cube, and
  // reading the coordinate back. Each table is a function from
  // (coordinate, move) to the new coordinate.
  {
    const c = freshCubie();
    for (let i = 0; i < N_TWIST; i++) {
      twistDecode(i, c.co);
      for (let m = 0; m < 18; m++) {
        const d = freshCubie(); d.co = c.co.slice(); twistDecode(i, d.co);
        applyMove(d.cp, d.co, d.ep, d.eo, m);
        twistMove[i * 18 + m] = twistEncode(d.co);
      }
    }
    for (let i = 0; i < N_FLIP; i++) {
      for (let m = 0; m < 18; m++) {
        const d = freshCubie(); flipDecode(i, d.eo);
        applyMove(d.cp, d.co, d.ep, d.eo, m);
        flipMove[i * 18 + m] = flipEncode(d.eo);
      }
    }
    for (let i = 0; i < N_SLICE; i++) {
      for (let m = 0; m < 18; m++) {
        const d = freshCubie(); sliceDecode(i, d.ep);
        applyMove(d.cp, d.co, d.ep, d.eo, m);
        sliceMove[i * 18 + m] = sliceEncode(d.ep);
      }
    }
    for (let i = 0; i < N_CP; i++) {
      for (let m = 0; m < 18; m++) {
        const d = freshCubie(); permDecode(i, 8, d.cp);
        applyMove(d.cp, d.co, d.ep, d.eo, m);
        cpMove[i * 18 + m] = cpEncode(d.cp);
      }
    }
    // Phase two tables: only the ten phase-two moves, and only states that
    // are already in G1 (up/down edges on 0..7, slice edges on 8..11).
    for (let i = 0; i < N_CP; i++) {
      for (let k = 0; k < 10; k++) {
        const d = freshCubie(); permDecode(i, 8, d.ep);
        applyMove(d.cp, d.co, d.ep, d.eo, MOVES2[k]);
        epUDMove[i * 10 + k] = epUDEncode(d.ep);
      }
    }
    for (let i = 0; i < N_SLICE_PERM; i++) {
      for (let k = 0; k < 10; k++) {
        const d = freshCubie();
        const p = permDecode(i, 4, [0, 0, 0, 0]);
        for (let j = 0; j < 4; j++) d.ep[8 + j] = 8 + p[j];
        applyMove(d.cp, d.co, d.ep, d.eo, MOVES2[k]);
        slicePermMove[i * 10 + k] = slicePermEncode(d.ep);
      }
    }
  }
  // Pruning tables by breadth-first search from the solved state. A table
  // entry is the fewest moves that bring that combined coordinate home;
  // the search uses the largest of the tables that apply as its estimate.
  function bfs(size, moves, next) {
    const dist = new Uint8Array(size).fill(255);
    const queue = new Int32Array(size);
    dist[0] = 0; queue[0] = 0;
    let head = 0, tail = 1;
    while (head < tail) {
      const cur = queue[head++];
      const d = dist[cur] + 1;
      for (let k = 0; k < moves.length; k++) {
        const nxt = next(cur, moves[k], k);
        if (dist[nxt] === 255) { dist[nxt] = d; queue[tail++] = nxt; }
      }
    }
    return dist;
  }
  const allMoves = [];
  for (let m = 0; m < 18; m++) allMoves.push(m);
  const twistSlice = bfs(N_TWIST * N_SLICE, allMoves, (i, m) => {
    const slice = i % N_SLICE, twist = (i / N_SLICE) | 0;
    return twistMove[twist * 18 + m] * N_SLICE + sliceMove[slice * 18 + m];
  });
  const flipSlice = bfs(N_FLIP * N_SLICE, allMoves, (i, m) => {
    const slice = i % N_SLICE, flip = (i / N_SLICE) | 0;
    return flipMove[flip * 18 + m] * N_SLICE + sliceMove[slice * 18 + m];
  });
  const cpSlice = bfs(N_CP * N_SLICE_PERM, MOVES2, (i, m, k) => {
    const sp = i % N_SLICE_PERM, cp = (i / N_SLICE_PERM) | 0;
    return cpMove[cp * 18 + m] * N_SLICE_PERM + slicePermMove[sp * 10 + k];
  });
  const epSlice = bfs(N_CP * N_SLICE_PERM, MOVES2, (i, m, k) => {
    const sp = i % N_SLICE_PERM, ep = (i / N_SLICE_PERM) | 0;
    return epUDMove[ep * 10 + k] * N_SLICE_PERM + slicePermMove[sp * 10 + k];
  });
  T = { twistMove, flipMove, sliceMove, cpMove, epUDMove, slicePermMove, twistSlice, flipSlice, cpSlice, epSlice };
  return T;
}

// ------------------------------------------------------------------
// The search. One run of the two-phase search below, over a single
// cube, finds a first solution and then keeps looking for shorter ones
// until its node budget is spent. Nodes, not time, are the budget, so
// the answer is the same on every machine and on every run.
// ------------------------------------------------------------------

function oppFace(f) { return f < 3 ? f + 3 : f - 3; }
// Phase one move order: faces U D R L F B, powers quarter, prime, half.
// Trying the up/down faces first puts the cube into G1 sooner on average,
// and the power order keeps half turns (which do not twist a face) last.
const MOVE_ORDER = [];
for (const f of [0, 3, 1, 4, 2, 5]) for (const p of [0, 2, 1]) MOVE_ORDER.push(f * 3 + p);
// Phase two move order, same face order, quarter turns first.
const PHASE2_ORDER = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16];

function solveVariant(start, budget) {
  const tb = buildTables();
  // Edge permutation of each move, as "new[to] = old[perm[to]]", built
  // once from the base turns, so phase one can update the edge array by
  // touching only the four edges a face turn actually moves.
  const edgePerm = [];
  for (let m = 0; m < 18; m++) {
    const d = freshCubie();
    applyMove(d.cp, d.co, d.ep, d.eo, m);
    edgePerm.push(d.ep.slice());
  }
  const edgeMoved = edgePerm.map((perm) => {
    const out = [];
    for (let to = 0; to < 12; to++) if (perm[to] !== to) out.push(to);
    return out;
  });
  // For each move, where each moved edge's new value comes from, as an
  // index into the saved four values, so phase one never searches.
  const edgeSource = edgePerm.map((perm, m) => {
    const moved = edgeMoved[m];
    return moved.map((to) => moved.indexOf(perm[to]));
  });
  const move2Index = new Int8Array(18).fill(-1);
  for (let k = 0; k < MOVES2.length; k++) move2Index[MOVES2[k]] = k;

  let spent = 0;
  let best = null;
  let bestLen = 23;
  let stop = false;
  const path = new Int8Array(32);
  const twist0 = twistEncode(start.co);
  const flip0 = flipEncode(start.eo);
  const slice0 = sliceEncode(start.ep);
  const cp0 = cpEncode(start.cp);

  function dist1(twist, flip, slice) {
    return Math.max(tb.twistSlice[twist * N_SLICE + slice], tb.flipSlice[flip * N_SLICE + slice]);
  }
  function dist2(cpIdx, epIdx, spIdx) {
    return Math.max(tb.cpSlice[cpIdx * N_SLICE_PERM + spIdx], tb.epSlice[epIdx * N_SLICE_PERM + spIdx]);
  }

  function phase2(depth, togo, cpIdx, epIdx, spIdx, lastFace) {
    if (++spent > budget) { stop = true; return false; }
    if (togo === 0) return cpIdx === 0 && epIdx === 0 && spIdx === 0;
    if (dist2(cpIdx, epIdx, spIdx) > togo) return false;
    for (let oi = 0; oi < PHASE2_ORDER.length; oi++) {
      const m = PHASE2_ORDER[oi];
      const face = (m / 3) | 0;
      if (face === lastFace) continue;
      if (lastFace !== 6 && face === oppFace(lastFace) && face < lastFace) continue;
      const k = move2Index[m];
      path[depth] = m;
      if (phase2(depth + 1, togo - 1, tb.cpMove[cpIdx * 18 + m], tb.epUDMove[epIdx * 10 + k], tb.slicePermMove[spIdx * 10 + k], face)) return true;
      if (stop) return false;
    }
    return false;
  }

  function tryPhase2(d1, cpIdx, epIdx, spIdx, lastFace) {
    const d2min = dist2(cpIdx, epIdx, spIdx);
    for (let d2 = d2min; d1 + d2 < bestLen; d2++) {
      if (phase2(d1, d2, cpIdx, epIdx, spIdx, lastFace)) {
        best = Array.from(path.subarray(0, d1 + d2));
        bestLen = d1 + d2;
        if (bestLen <= 17) stop = true;
        return;
      }
      if (stop) return;
    }
  }

  function phase1(depth, togo, twist, flip, slice, cpIdx, ep, lastFace) {
    if (++spent > budget) { stop = true; return; }
    if (togo === 0) {
      if (twist === 0 && flip === 0 && slice === 0) {
        if (depth === 0 || !IN_MOVES2[path[depth - 1]]) {
          tryPhase2(depth, cpIdx, epUDEncode(ep), slicePermEncode(ep), lastFace);
        }
      }
      return;
    }
    if (dist1(twist, flip, slice) > togo) return;
    for (let oi = 0; oi < MOVE_ORDER.length; oi++) {
      const m = MOVE_ORDER[oi];
      const face = (m / 3) | 0;
      if (face === lastFace) continue;
      if (lastFace !== 6 && face === oppFace(lastFace) && face < lastFace) continue;
      path[depth] = m;
      const moved = edgeMoved[m];
      const perm = edgePerm[m];
      const saved = [ep[moved[0]], ep[moved[1]], ep[moved[2]], ep[moved[3]]];
      const src = edgeSource[m];
      // Apply the edge permutation from the saved values: the new value
      // at a moved position is the saved value that sat at its source.
      for (let i = 0; i < 4; i++) ep[moved[i]] = saved[src[i]];
      phase1(depth + 1, togo - 1, tb.twistMove[twist * 18 + m], tb.flipMove[flip * 18 + m], tb.sliceMove[slice * 18 + m], tb.cpMove[cpIdx * 18 + m], ep, face);
      for (let i = 0; i < 4; i++) ep[moved[i]] = saved[i];
      if (stop) return;
    }
  }

  for (let d1 = 0; d1 < bestLen && !stop; d1++) {
    const ep = start.ep.slice();
    phase1(0, d1, twist0, flip0, slice0, cp0, ep, 6);
  }
  return { moves: best, nodes: Math.min(spent, budget) };
}

// Solve one cube, trying the cube and its inverse and keeping the shorter
// answer. The inverse's two-phase search often lands on a much shorter
// solution than the cube's own, for the same node budget.
const NODES_PER_VARIANT = 4000000;
function solveCube(start) {
  const a = solveVariant(start, NODES_PER_VARIANT);
  let best = a.moves;
  // If the first variant already reached 17 or less, the inverse is not
  // worth its budget; otherwise spend the same budget on it.
  if (!best || best.length > 17) {
    const inv = invertCube(start);
    const b = solveVariant(inv, NODES_PER_VARIANT);
    if (b.moves) {
      const back = invertMoves(b.moves);
      if (!best || back.length < best.length) best = back;
    }
  }
  if (!best) {
    // Last resort: a fresh, larger run on the cube itself. This should
    // not happen for the cubes in this competition, whose first solution
    // needs well under a few million nodes, but an unanswered cube is
    // worth far less than a slow one.
    const c = solveVariant(start, NODES_PER_VARIANT * 3);
    best = c.moves;
  }
  return best;
}

// ------------------------------------------------------------------
// Driver: one run answers every cube under /input, in /output.
// ------------------------------------------------------------------

const INPUT = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(INPUT).sort()) {
  const text = readFileSync(join(INPUT, id, 'cube.txt'), 'utf8').trim();
  const cube = fromFacelets(text);
  if (cube === null) throw new Error(`${id}/cube.txt names no cube`);
  const moves = solveCube(cube);
  mkdirSync(join(OUTPUT, id), { recursive: true });
  writeFileSync(join(OUTPUT, id, 'solution.txt'), (moves ?? []).map((m) => MOVE_NAMES[m]).join(' ') + '\n');
}
