# Sharir–Schorr shortest paths on convex polyhedra

Shortest paths along the boundary of a convex polytope avoid its vertices, unfold to straight segments and do not cross; a shortest path between two given boundary points can be computed in n cubed log n time.

**Theorem (Sharir and Schorr, 1986).** Running times are in the real RAM model (exact arithmetic on real numbers at unit cost, including square roots and comparisons). Let $P \subset \mathbb{R}^3$ be a compact convex polytope with nonempty interior and $n$ vertices (extreme points), given by the coordinates of its vertices and its facets with their incidences; points of $\partial P$ that are not extreme points, including points in the relative interior of edges and facets, are not vertices, so no artificial flat vertices arise. For $p, q \in \partial P$ let $d(p, q)$ be the infimum of Euclidean lengths of paths in $\partial P$ from $p$ to $q$; it is attained. (i) Every shortest path in $\partial P$ contains no vertex of $P$ in its relative interior (its endpoints may be vertices), is straight inside each facet, and unfolds along the sequence of facets it crosses to a straight segment. (ii) Any two distinct shortest paths starting at the same point $s$ either intersect only in $s$ and possibly a common endpoint, or one of them is an initial portion of the other; in particular a point may be joined to $s$ by several shortest paths (ties), which pairwise meet only at their ends. (iii) Given $s, t \in \partial P$, a shortest path from $s$ to $t$ in $\partial P$, represented by the sequence of edges it crosses and the crossing points, can be computed in $O(n^3 \log n)$ time.

The algorithm computes, as an intermediate structure, the edge sequences of shortest paths from $s$; only the two-point bound printed in the source's abstract is recorded here.

## Expansion

(i) At a vertex $v$ of a 3-polytope with nonempty interior the face angles sum to less than $2\pi$, so a path through $v$ makes an angle less than $\pi$ on one side and can be shortened there; elsewhere a shortest path is locally a straight segment in the unfolding of the facets it meets. (ii) If two shortest paths from $s$ meet at a point $x$ that is not a common endpoint, their parts from $s$ to $x$ are both shortest; if these parts differ, replacing one by the other produces a shortest path with a corner at $x$ unless both arrive at $x$ in the same direction, and in that case, because geodesics avoiding vertices are determined by a point and a direction, the two parts coincide. So the parts agree up to $x$ and, continuing in the same direction, agree until one path ends.

(iii) By (i) a shortest path is determined by its edge sequence and the unfolding of that sequence. Sharir and Schorr propagate from $s$ a subdivision of every edge into intervals of points reached by shortest paths with the same edge sequence, in increasing order of distance; the non-crossing property (ii) limits how these intervals can interleave, and sorting the candidate unfoldings gives the $O(n^3 \log n)$ bound. The path to $t$ is then read off by unfolding the edge sequence of the interval containing $t$.

Key unstated prerequisites needed before this node is ready for formalization:

- Angle deficits at the vertices of a convex polytope with nonempty interior
- Unfolding of facet sequences and local straightness of geodesics on polyhedral surfaces
- Non-crossing of shortest paths from a common source and the treatment of ties
- Propagation of edge-sequence intervals in order of distance

## Depends on

None.

## Proof depends on

- [Running time of dense Dijkstra](../../../graph-algorithms/shortest-paths/dijkstra-s-algorithm/dijkstra-time.md)

## Sources

- M. Sharir and A. Schorr, "On shortest paths in polyhedral spaces", *SIAM Journal on Computing* 15(1) (1986), 193–215, [https://doi.org/10.1137/0215014](https://doi.org/10.1137/0215014) (shortest paths on the surface of a convex polyhedron, stated in the abstract).
