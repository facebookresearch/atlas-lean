# Number of triangles and edges of a triangulation

Let $P$ be a set of $n \ge 3$ points in $\mathbb{R}^2$, not all on one line. A *triangulation* of $P$ is a maximal planar subdivision with vertex set $P$: a maximal set of closed segments with endpoints in $P$ that meet only in common endpoints and contain no other point of $P$; its bounded faces are triangles whose union is $\operatorname{conv}(P)$.

If $k$ points of $P$ lie on the boundary of $\operatorname{conv}(P)$, then every triangulation of $P$ has exactly $2n - 2 - k$ triangles and $3n - 3 - k$ edges.

## Depends on

- [Convex hull of a finite planar point set](../../../planar-and-combinatorial-geometry/convex-hull-algorithms/part-01/convex-hull-of-a-finite-planar-point-set.md)

## Proof depends on

- [Euler's formula for connected plane graphs](../../../../../GraphTheory/planar-graphs-and-minors/euler-s-formula-for-connected-plane-graphs.md)

## Sources

- *Geometric Algorithms*, course slides, Utrecht University, 2023, "Delaunay triangulations", <https://ics-websites.science.uu.nl/docs/vakken/ga/2023/slides/slides9.pdf>: slide 6, the definition of a triangulation of a point set as a maximal planar subdivision and its complexity, $2n - 2 - k$ triangles and $3n - 3 - k$ edges
- D. M. Mount, *CMSC 754: Computational Geometry*, lecture notes, University of Maryland, Spring 2020, <https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf>: Lecture 12, the counts $2n - 2 - h$ triangles and $3n - 3 - h$ edges for the Delaunay triangulation
