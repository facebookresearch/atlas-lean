# Minimum-weight triangulations

**Question as posed (TOPP 1).** A straight-line triangulation of a planar point set uses the points as vertices and partitions their convex hull into triangles. Can a triangulation minimizing the sum of the lengths of all its edges be found in polynomial time?

**Published result.** Mulzer and Rote proved that computing a minimum-weight triangulation is NP-hard.

Related Atlas material: [Delaunay triangulation](../../../proximity-and-geometric-algorithms/delaunay-triangulations/delaunay-triangulation.md); [Number of triangles and edges of a triangulation](../../../proximity-and-geometric-algorithms/delaunay-triangulations/number-of-triangles-and-edges-of-a-triangulation.md).

## Depends on

- [Convex hull of a finite planar point set](../../convex-hull-algorithms/part-01/convex-hull-of-a-finite-planar-point-set.md)
- [The complexity class P](../../../../../TheoryOfComputation/structural-complexity/time-and-space-classes/the-classes-p-np-and-conp/p.md)

The weight of a triangulation is the total Euclidean length of its edges.

## Proof depends on

The question does not assume an answer.

## Expansion

Separate triangulations on the given vertices from the variant permitting Steiner points. In the latter variant TOPP also asks if a minimum is attained.

## Sources

- [The Open Problems Project, problem 1](https://topp.openproblem.net/p1).
- [Minimum-weight triangulation is NP-hard](https://doi.org/10.1145/1346330.1346336).
