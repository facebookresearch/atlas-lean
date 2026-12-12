# Simpler deterministic linear-time polygon triangulation

**Question (TOPP 10).** The question has two parts of different kinds.

1. *The time requirement.* The algorithm must be deterministic and must [triangulate](../../polygons-and-triangulations/diagonals-and-triangulations-of-a-simple-polygon.md) every [simple polygon](../../polygons-and-triangulations/simple-polygons.md) with $n$ vertices, given as its cyclic list of vertices, in $O(n)$ worst-case time. [Chazelle's algorithm](../../polygons-and-triangulations/chazelle-deterministic-linear-time-polygon-triangulation.md) meets this requirement.
2. *The comparison.* Among such algorithms, is there one that is significantly simpler than Chazelle's? This is a qualitative comparison: the source defines no numerical measure of simplicity, so this part is not a mathematical statement.

## Depends on

- [Simple polygons](../../polygons-and-triangulations/simple-polygons.md)
- [Diagonals and triangulations of a simple polygon](../../polygons-and-triangulations/diagonals-and-triangulations-of-a-simple-polygon.md)
- [Chazelle's deterministic linear-time polygon triangulation](../../polygons-and-triangulations/chazelle-deterministic-linear-time-polygon-triangulation.md)

## Proof depends on

The question does not assume an answer.

## Remarks

TOPP 10 asks for a deterministic linear-time algorithm that is significantly simpler than Chazelle's (Statement). Simpler randomized algorithms are known, with running times close to linear (Seidel) or linear in expectation (Amato, Goodrich and Ramos); randomized expected linear time does not establish deterministic worst-case time (Partial and Related Results). A related question asks for a simple linear-time algorithm that computes a shortest path in a simple polygon without first running a more complicated triangulation algorithm (Related Open Problems).

## Sources

- [The Open Problems Project, problem 10](https://topp.openproblem.net/p10), source file `Problems/P.000010` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): Statement, Status/Conjectures, Partial and Related Results, and Related Open Problems.
- B. Chazelle, "Triangulating a simple polygon in linear time", *Discrete & Computational Geometry* 6 (1991), 485–524.
- R. Seidel, "A simple and fast incremental randomized algorithm for computing trapezoidal decompositions and for triangulating polygons", *Computational Geometry: Theory and Applications* 1 (1991), 51–64.
- N. M. Amato, M. T. Goodrich and E. A. Ramos, "A randomized algorithm for triangulating a simple polygon in linear time", *Discrete & Computational Geometry* 26 (2001), 245–265.
