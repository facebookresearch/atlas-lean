# Shortest paths among polygonal obstacles

**Question as posed (TOPP 21).** Take $h$ pairwise disjoint polygonal obstacles in the plane with $n$ vertices in total. Can Euclidean shortest paths that avoid the obstacles be computed in $O(n+h\log h)$ time using $O(n)$ space?

**Published result.** Wang achieves the stated time and space bounds for a single-source shortest-path map when a triangulation of the free space is supplied.

Related Atlas material: [Diagonals and triangulations of a simple polygon](../../polygons-and-triangulations/part-01/diagonals-and-triangulations-of-a-simple-polygon.md).

## Depends on

- [Simple polygons](../../polygons-and-triangulations/part-03/simple-polygons.md)

## Proof depends on

The question does not assume an answer.

## Expansion

Distinguish building a map from answering a query in that map, and record whether a triangulation of the free space is supplied.

## Sources

- [The Open Problems Project, problem 21](https://topp.openproblem.net/p21).
- [A New Algorithm for Euclidean Shortest Paths in the Plane](https://doi.org/10.1145/3580475).
