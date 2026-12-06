# Rubik's Cube Solver

A two-phase Rubik's cube solver in a single TypeScript file, built for
make.fun's [Build the best Rubik's Cube solver, 6 December 2026](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206) bounty.

It solves scrambled 3x3x3 cubes as short as it can in the half-turn metric:
stage one turns the cube into Kociemba's G1 subgroup (all edges and corners
oriented, slice edges in the slice), stage two solves inside G1. Both stages
are searched by iterative deepening guided by pruning tables that are built
at start-up from the cube's geometry, and the search counts nodes, never the
clock, so two runs give identical answers. Each cube is also solved through
its inverse, and the shorter of the two answers is kept.

Run it locally on the practice set:

```
mkdir -p out && MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

It reads `/input/<id>/cube.txt` for each cube and writes
`/output/<id>/solution.txt`. On the practice set it scores 692,437, against
585,405 for the house two-phase baseline.
