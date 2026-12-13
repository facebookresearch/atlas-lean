# Chew's O(n log n) constrained Delaunay triangulation

The constrained Delaunay triangulation of a planar straight-line graph with n vertices, a triangulation of the convex hull of its vertices that contains every graph edge and is as Delaunay as visibility allows, can be computed in O(n log n) time by a divide and conquer over vertical strips.

**Theorem (Chew, 1989).** Running times are in the real RAM model (exact arithmetic $+, -, \times, \div$ and comparisons of real numbers at unit cost). Let $V \subset \mathbb{R}^2$ be a set of $n \ge 3$ points, not all on one line, and let $E$ be a set of closed segments with endpoints in $V$ such that two segments of $E$ meet at most in a common endpoint and no segment of $E$ contains a point of $V$ other than its endpoints. A *triangulation of $(V, E)$* is a triangulation of $V$ (a maximal planar subdivision with vertex set $V$, whose triangles cover $\operatorname{conv}(V)$) that contains every segment of $E$ as an edge. A point $q \in V$ is *visible* from a triangle $\Delta$ if for some point $p$ in the interior of $\Delta$ the relative interior of the segment $pq$ meets no segment of $E$. A triangulation $T$ of $(V, E)$ is a *constrained Delaunay triangulation* if for every triangle $\Delta$ of $T$ no point of $V$ lying in the open disk bounded by the circumcircle of $\Delta$ is visible from $\Delta$. Then $(V, E)$ has a constrained Delaunay triangulation, and if no four points of $V$ lie on a common circle, a constrained Delaunay triangulation of $(V, E)$ can be computed in $O(n \log n)$ time.

The output triangulates all of $\operatorname{conv}(V)$: regions enclosed by segments of $E$, such as the holes of a polygonal domain, are triangulated as well and are discarded afterwards when a domain with holes is to be meshed. Points of $V$ on the circumcircle itself are not excluded, so cocircular ties do not violate the criterion; the cocircularity assumption is used only for the running-time statement, which is stated here in that weaker form.

## Expansion

Existence is the standard fact that a triangulation of $(V,E)$ in which every edge not in $E$ is locally Delaunay is constrained Delaunay, together with termination of flipping non-locally-Delaunay unconstrained edges. Chew's algorithm sorts $V$ by $x$-coordinate (ties by $y$-coordinate) and works with vertical slabs, each initially containing one vertex; within a slab, segments of $E$ that cross it completely act as boundaries. Adjacent groups of slabs are merged pairwise, as in the Guibas–Stolfi divide and conquer, by a merge that sweeps upward along the dividing line, creating cross edges by in-circle tests restricted to mutually visible vertices and treating each constraint segment crossing the dividing line as a forced edge.

Chew shows that the merge can be organized so that the total work obeys $T(n) = 2T(n/2) + O(n)$, which gives $O(n\log n)$; the presorting costs $O(n \log n)$ as well. Correctness of each merge follows from the local characterization: every edge it creates or keeps that is not in $E$ is locally Delaunay with respect to visible vertices.

Key unstated prerequisites needed before this node is ready for formalization:

- Constrained Delaunay triangulations, visibility blocked by constraint segments, and their existence
- The local characterization: a triangulation of $(V,E)$ whose unconstrained edges are locally Delaunay is constrained Delaunay
- The Guibas–Stolfi merge step for Delaunay triangulations separated by a line

## Depends on

- [Existence of constrained Delaunay triangulations](../../delaunay-triangulations/existence-of-constrained-delaunay-triangulations.md)
- [Delaunay triangulation](../../delaunay-triangulations/delaunay-triangulation.md)

## Proof depends on

- [Existence of constrained Delaunay triangulations](../../delaunay-triangulations/existence-of-constrained-delaunay-triangulations.md)
- [Delaunay triangulation](../../delaunay-triangulations/delaunay-triangulation.md)
- [Delaunay's theorem on locally Delaunay triangulations](../../delaunay-triangulations/delaunay-s-theorem-on-locally-delaunay-triangulations.md)

## Sources

- L. P. Chew, "Constrained Delaunay triangulations", *Algorithmica* 4 (1989), 97–108, [https://doi.org/10.1007/bf01553881](https://doi.org/10.1007/bf01553881) (main theorem, stated in the abstract and introduction).
