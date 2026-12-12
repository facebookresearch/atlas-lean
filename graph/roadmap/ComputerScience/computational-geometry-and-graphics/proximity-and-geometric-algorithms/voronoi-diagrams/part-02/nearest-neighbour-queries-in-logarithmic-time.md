# Nearest-neighbour queries in logarithmic time

Let $P$ be a nonempty set of $n$ points in $\mathbb{R}^2$. In $O(n \log n)$ time one can build a data structure of size $O(n)$ that, for any query point $q \in \operatorname{conv}(P)$, finds a nearest neighbour of $q$ in $P$ in $O(\log n)$ time. If $P$ is not contained in a line, compute the Voronoi diagram by Fortune's sweep, triangulate it restricted to the hull and answer queries by point location in Kirkpatrick's hierarchy. If $P$ lies on a line, sort it along the line; a query point, which then lies on that segment, is returned if it is a site, and otherwise located by binary search and compared with its predecessor and successor in $P$.

## Depends on

- [Voronoi diagram of a planar point set](voronoi-diagram.md)

## Proof depends on

- [Kirkpatrick's point location structure](../../point-location/part-01/kirkpatrick-s-point-location-structure.md)
- [Fortune's algorithm](../part-01/fortune-s-algorithm.md)
- [The Delaunay graph is dual to the Voronoi diagram](../../delaunay-triangulations/part-02/the-delaunay-graph-is-dual-to-the-voronoi-diagram.md)

## Sources

- *Computational Geometry*, lecture notes, ETH Zürich, autumn 2013, Chapter 9 (Voronoi diagrams), <https://ti.inf.ethz.ch/ew/courses/CG13/lecture/Chapter%209.pdf>: Corollary 9.18 (nearest neighbour search) and Theorem 9.17 (point location in a triangulation in $O(\log n)$ time after $O(n)$ preprocessing)
