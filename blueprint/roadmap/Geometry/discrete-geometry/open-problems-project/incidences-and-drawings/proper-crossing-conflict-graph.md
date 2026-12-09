# The proper-crossing conflict graph of a complete geometric graph

Let $P$ be a finite set of planar points with no three collinear. Draw the complete graph on $P$ using the segment between each pair of points. Define the *proper-crossing conflict graph* $X(P)$ to have one vertex for each of these segments. Two such vertices are adjacent exactly when their segments intersect in a point interior to both segments. In particular, segments that only share an endpoint are not adjacent.

An independent set in $X(P)$ is an edge set of a plane subgraph of the fixed drawing. Consequently a proper vertex coloring of $X(P)$ is the same as a partition of the segments into crossing-free color classes, with unused colors discarded. This is not proper edge coloring of the abstract complete graph: two segments incident to the same point may use the same color. A *crossing family* is a set of pairwise properly crossing segments, so it gives a clique in $X(P)$.

## Expansion

Statement prerequisites:

- [Sets with no three collinear points](../../part-01/convex-and-general-position-of-point-sets/non-trilinear.md).
- Line segment interiors, independent sets, cliques, and proper vertex coloring.

## Sources

- [The Open Problems Project, problem 75](https://topp.openproblem.net/p75), the coloring condition and its plane-subgraph formulation.
- T. Antić, M. Balko, and B. Vogtenhuber, [*Crossing and Non-Crossing Families*](https://doi.org/10.4230/LIPIcs.GD.2025.19), GD 2025, §1 and §1.1, crossing families and plane subgraphs of complete geometric graphs.
