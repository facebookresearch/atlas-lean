# Dense point sets admit a fixed-proportion saving in plane partitions

For a set $P$ of $n\ge 2$ distinct planar points, let $D(P)$ be the largest distance between two points of $P$ divided by the smallest distance between distinct points of $P$. Call $P$ *$\alpha$-dense* when $D(P)\le\alpha\sqrt n$. Fix $\alpha\ge 2^{1/2}3^{1/4}\pi^{-1/2}$.

There is a constant $0<c(\alpha)<1$ such that, for every $\alpha$-dense set of $n$ points in general position, the complete geometric graph on those points admits an edge partition into at most $c(\alpha)n$ plane subgraphs. The constant is independent of $n$ and the particular set for this fixed $\alpha$. This theorem is about the spacing of the point set, not about the edge density of a graph with some segments missing.

## Depends on

- [The proper-crossing conflict graph of a complete geometric graph](proper-crossing-conflict-graph.md).
- Euclidean distances and the interior of a triangle.

## Proof depends on

The proof uses a large subset on which a saving can be obtained, then extends the partition to all the points. A plane star consists of the edges from a center to a set of its neighbors; they do not properly cross.

## Expansion

- State the four-cluster condition of Lemma 7: the clusters have equal size $m$, and for every transversal the point in the fourth cluster lies inside the triangle formed by the other three. Check the three families of paired stars that cover the complete graph on the clusters with $3m$ plane subgraphs. Deleting duplicate edges makes this a partition.
- Split the proof of the linear-size clusters into the occupancy bound, the count of rich grid cells, and the placement of four rich cells whose point sets meet the transversal condition (Lemmas 8–10).
- Extend the saving using Lemma 6: use one star per remaining point and assign an edge counted by two stars to just one. Include the bounded-$n$ case handled by the $n-1$ star partition.

## Sources

- A. Dumitrescu and J. Pach, [*Partitioning Complete Geometric Graphs on Dense Point Sets into Plane Subgraphs*](https://doi.org/10.4230/LIPIcs.GD.2024.9), GD 2024, §1, Theorem 2, and §2, Lemmas 6–10.
