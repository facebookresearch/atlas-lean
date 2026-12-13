# Chew's triangular-distance Delaunay graph is a planar 2-spanner

For a fixed equilateral triangle, joining two points whenever some homothet of the triangle has both on its boundary and no point inside gives a plane graph in which every two points are joined by a path at most twice their Euclidean distance.

**Theorem (Chew, 1989).** Fix a closed equilateral triangle $T \subset \mathbb{R}^2$. A *homothet* of $T$ is a set $\lambda T + t$ with $\lambda > 0$ and $t \in \mathbb{R}^2$ (translations and positive scalings only, so all homothets have the orientation of $T$). Let $P \subset \mathbb{R}^2$ be a finite set with $|P| \ge 2$ in general position with respect to $T$: no two points of $P$ lie on a line parallel to a side of $T$, and no four points of $P$ lie on the boundary of a common homothet of $T$. The *triangular-distance Delaunay graph* $DT_T(P)$ has vertex set $P$ and an edge $uv$ ($u \ne v$) exactly when some homothet of $T$ has $u$ and $v$ on its boundary and no point of $P$ in its interior; equivalently, it is the dual of the Voronoi diagram of $P$ for the convex distance function whose unit ball is $T$ (with any interior point as centre). Then $DT_T(P)$, drawn with straight-line edges, is a plane graph, so it has at most $3|P| - 6$ edges when $|P| \ge 3$, and for all $u, v \in P$ it contains a $u$–$v$ path of Euclidean length at most $2\|u - v\|$.

Rotations of $T$ change the graph, which is why the orientation is fixed; the general-position conditions exclude ties among empty homothets and collinear overlapping edges. This statement is distinct from Chew's earlier result (1986) for the Delaunay graph of the $L_1$ metric, whose empty regions are squares rotated by $45^\circ$, with a different stretch bound.

## Expansion

Planarity follows as for Euclidean Delaunay graphs: two crossing edges would give two empty homothets each having both endpoints of its edge on its boundary, and comparing two homothets of the same convex set, whose boundaries cross at most twice, places an endpoint of one edge in the interior of the other homothet, unless four points lie on one boundary or two on a line parallel to a side. For the stretch bound Chew follows the triangles of the graph crossed by the segment $uv$ together with their empty circumscribed homothets; since all homothets have the same orientation, the successive empty homothets along $uv$ can be compared side by side, and an induction along this sequence bounds the length of a walk along the boundary of the crossed triangles by $2\|u - v\|$.

Key unstated prerequisites needed before this node is ready for formalization:

- Delaunay graphs for convex distance functions and the empty-homothet characterization of their edges
- Planarity of convex-distance Delaunay graphs under the general-position hypotheses
- Chew's inductive comparison of a boundary walk along the crossed triangles with the empty homothets met by the segment
- Geometric spanners and the edge bound for simple plane graphs

## Depends on

- [Geometric spanner](../geometric-spanner.md)

## Proof depends on

- [Geometric spanner](../geometric-spanner.md)

## Sources

- L. P. Chew, "There are planar graphs almost as good as the complete graph", *Journal of Computer and System Sciences* 39(2) (1989), 205–219, [https://doi.org/10.1016/0022-0000(89)90044-5](https://doi.org/10.1016/0022-0000%2889%2990044-5) (main theorem, stated in the abstract).
