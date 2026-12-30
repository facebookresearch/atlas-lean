# Minimum-weight triangulation of a simple polygon

Let $P$ be a simple planar polygon with $n\geq 3$ distinct boundary vertices given in cyclic order. Thus the boundary segments form a simple closed curve. A triangulation of $P$ partitions the closed polygonal region into nondegenerate triangles meeting only along common faces and uses exactly the boundary vertices of $P$. Its weight is the sum of the Euclidean lengths of its distinct edges, including the boundary edges.

A minimum-weight triangulation of $P$ can be found in $O(n^3)$ time in the idealized model of §4.2, which permits exact arithmetic with edge lengths and constant-time comparisons of sums of those lengths. The boundary contributes the same weight to every triangulation, so it is enough to minimize the sum of the lengths of the internal diagonals.

## Depends on

- [The edge-length objective for triangulations](minimum-weight-triangulation-of-a-planar-point-set.md). Here the region to be triangulated is $P$, not the convex hull of its vertices.

## Proof depends on

- Dynamic programming over boundary chains closed by admissible diagonals. For a subpolygon, the triangle incident to its closing side splits the optimization into the two remaining boundary chains. An adjacent pair of boundary vertices has zero internal cost. There are $O(n^2)$ intervals of boundary vertices and at most $n$ third vertices to consider per interval.

## Remarks

The cubic bound is an operation count in the stated arithmetic model, not a polynomial bit-time bound for exact comparisons of arbitrary sums of Euclidean lengths.

## Sources

- Wolfgang Mulzer and Günter Rote, [*Minimum-Weight Triangulation is NP-hard*](https://doi.org/10.1145/1346330.1346336) (2008), [revised technical report](https://arxiv.org/pdf/cs/0601002), §4.2, Proposition 4.2 and the arithmetic-model qualification, pp. 10–11.
