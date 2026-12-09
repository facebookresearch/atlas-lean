# Dense point sets admit a fixed-proportion saving in plane partitions

Fix a real $\alpha\geq 2^{1/2}3^{1/4}\pi^{-1/2}$. There is a constant $0<c(\alpha)<1$ such that for every $n\geq2$ and every $\alpha$-dense set $P$ of $n$ planar points in general position, the edges of the complete geometric graph on $P$ can be partitioned into at most $c(\alpha)n$ plane subgraphs. Each part is a star or a plane union of two vertex-disjoint stars. The constant is independent of $n$ and $P$ and can be chosen with $1-c(\alpha)=\Omega(\alpha^{-12})$ as $\alpha\to\infty$.

This is a theorem about spacing of the point set, not about the edge density of a given graph with some segments missing. It does not give a common saving for all choices of $\alpha$ or answer the general question for arbitrary point sets.

## Depends on

- [Density of a finite planar point set](density-of-a-planar-point-set.md) and general position (no three collinear).
- [The proper-crossing conflict graph of a complete geometric graph](../proper-crossing-conflict-graph.md), for the plane partition and the Euclidean drawing of its edges.

## Proof depends on

- [Few vertices on the convex hull of an integer-grid set](lattice-hull-vertex-bound.md), with an absolute constant $C$, and [four rich cells with one point inside every transversal triangle](four-rich-cells-with-nested-transversals.md). Take an integer $k\geq3\alpha^2$ with $k>(24C\alpha^2)^3$ and $k=O(\alpha^6)$. Write $n_0=\lceil12k^2/\alpha^2\rceil$.
- [The four-cluster configuration admits a plane star-forest partition](four-cluster-plane-star-forests.md). For $n\geq n_0$, choose $m=\lceil n/(3k^2)\rceil$ sites from each of the four cells. Their induced complete geometric graph has a partition with at most $3m$ parts. [Extending it by stars](extend-plane-partition-by-stars.md) uses at most $(n-4m)+3m=n-m\leq(1-1/(3k^2))n$ parts of the claimed shapes.
- For $2\leq n\leq n_0$, order the vertices and put each edge in the star of its earlier endpoint. This uses at most $n-1\leq(1-1/n_0)n$ parts. Choose $c(\alpha)=1-\min\{1/n_0,1/(3k^2)\}$ so the same constant covers both ranges. Since $k=O(\alpha^6)$ and $n_0=O(\alpha^{10})$, the stated asymptotic saving follows.

## Sources

- A. Dumitrescu and J. Pach, [*Partitioning Complete Geometric Graphs on Dense Point Sets into Plane Subgraphs*](https://doi.org/10.4230/LIPIcs.GD.2024.9), GD 2024, Theorem 2, p. 9:2; Lemmas 6–10 and the final argument, pp. 9:3–9:7. The two sizes are combined above by taking a constant that works in both ranges.
