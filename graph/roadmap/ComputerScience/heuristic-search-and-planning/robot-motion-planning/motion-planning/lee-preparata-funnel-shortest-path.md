# Lee–Preparata funnel algorithm for shortest paths in a polygon

Given a triangulated simple polygon and two points in it, the Euclidean shortest path between them inside the polygon is unique and can be computed in linear time by maintaining a funnel along the sleeve of triangles.

**Theorem (Lee and Preparata, 1984).** Running times are in the real RAM model (exact arithmetic on real numbers at unit cost, including square roots and comparisons). Let $\Pi \subset \mathbb{R}^2$ be a closed simple polygon (the boundary together with its interior) with $n \ge 3$ vertices, given together with a triangulation by diagonals: a set of $n - 3$ pairwise non-crossing diagonals joining vertices of $\Pi$, with no Steiner points, cutting $\Pi$ into $n - 2$ triangles any two of which share nothing, a vertex, or a whole diagonal, with the adjacency of triangles across diagonals. Let $s, t \in \Pi$, each given with a triangle containing it (a point on a diagonal or at a vertex may be given with any incident triangle). Among all paths contained in $\Pi$ from $s$ to $t$ there is exactly one of minimum Euclidean length; it is a polygonal path whose interior vertices are reflex vertices of $\Pi$ (interior angle greater than $\pi$), and it can be computed in $O(n)$ time.

If the containing triangles are not given they can be found in $O(n)$ time by testing every triangle. In the source the linear-time funnel procedure follows a triangulation step that cost $O(n \log n)$ at the time, so the paper's overall bound for an untriangulated polygon is $O(n \log n)$; with Chazelle's linear-time triangulation the whole computation is linear. The funnel technique originates here; its extension to the shortest paths from one source to all vertices is due to Guibas, Hershberger, Leven, Sharir and Tarjan.

## Expansion

Existence follows by compactness, and local optimality forces a shortest path to be polygonal with bends only at reflex vertices of $\Pi$, turning around the vertex with the exterior of $\Pi$ on the inner side of the turn. Uniqueness: if two distinct shortest paths left a common point $a$ and met again first at $b$, their parts from $a$ to $b$ would bound a simple polygon $D \subseteq \Pi$ ($\Pi$ is simply connected). At every bend of either part the exterior of $\Pi$, hence of $D$, lies on the inner side of the turn, so the interior angle of $D$ there is at least $\pi$; the angles at $a$ and $b$ are positive. A simple polygon with $j$ vertices has angle sum $(j - 2)\pi$, which is less than $(j - 2)\pi$ plus the two positive angles at $a$ and $b$, a contradiction. The dual graph of the triangulation (a node per triangle, an arc per diagonal) is a tree, so there is a unique *sleeve*: the chain of triangles $\Delta_0, \dots, \Delta_m$ on the tree path from a triangle of $s$ to a triangle of $t$, separated by diagonals $d_1, \dots, d_m$. The shortest path stays in the sleeve, since it crosses each diagonal at most once and must cross exactly the diagonals separating $s$ from $t$.

*Funnel lemma.* For each $i$, the shortest paths from $s$ to the two endpoints of $d_i$ share an initial part ending at an apex $a_i$ and then split into two polygonal chains that are convex towards the inside of the funnel they bound with $d_i$. Passing from $d_i$ to $d_{i+1}$ adds one new vertex $v$; the funnel for $d_{i+1}$ is obtained by popping vertices from the end of one chain until the segment to $v$ is tangent to it (continuing past the apex onto the other chain if necessary, which moves the apex), then pushing $v$. Every vertex is pushed and popped at most once, so the total work is $O(n)$. Finally $t$ is treated as a last new vertex, and the path is the apex chain followed by the tangent chain to $t$.

Key unstated prerequisites needed before this node is ready for formalization:

- Triangulations of simple polygons by diagonals and the dual tree of a triangulation
- Existence and uniqueness of shortest paths in a simply connected polygon, with bends only at reflex vertices
- The funnel lemma: two inward-convex chains with a common apex, updated by tangent searches
- Amortized analysis of the push and pop operations

## Depends on

- [Diagonals and triangulations of a simple polygon](../../../computational-geometry/polygons-and-triangulations/diagonals-and-triangulations-of-a-simple-polygon.md)
- [The dual of a polygon triangulation is a tree](../../../computational-geometry/polygons-and-triangulations/the-dual-of-a-polygon-triangulation-is-a-tree.md)
- [Chazelle's linear-time polygon triangulation](../../../computational-geometry/polygons-and-triangulations/chazelle-s-linear-time-polygon-triangulation.md)

## Proof depends on

- [Diagonals and triangulations of a simple polygon](../../../computational-geometry/polygons-and-triangulations/diagonals-and-triangulations-of-a-simple-polygon.md)
- [The dual of a polygon triangulation is a tree](../../../computational-geometry/polygons-and-triangulations/the-dual-of-a-polygon-triangulation-is-a-tree.md)
- [Chazelle's linear-time polygon triangulation](../../../computational-geometry/polygons-and-triangulations/chazelle-s-linear-time-polygon-triangulation.md)

## Sources

- D. T. Lee and F. P. Preparata, "Euclidean shortest paths in the presence of rectilinear barriers", *Networks* 14(3) (1984), 393–410, [https://doi.org/10.1002/net.3230140304](https://doi.org/10.1002/net.3230140304) (the funnel algorithm for shortest paths inside a triangulated simple polygon, case (i) of the abstract).
