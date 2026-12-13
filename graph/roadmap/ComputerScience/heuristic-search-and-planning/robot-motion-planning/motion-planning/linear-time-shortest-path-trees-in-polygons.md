# Guibas–Hershberger–Leven–Sharir–Tarjan shortest path trees in polygons

For a triangulated simple polygon and a source point, the tree of shortest paths to all vertices, the visibility polygon of the source and its shortest path map can all be computed in linear time.

**Theorem (Guibas, Hershberger, Leven, Sharir and Tarjan, 1987).** Running times are in the real RAM model (exact arithmetic on real numbers at unit cost, including square roots and comparisons). Let $\Pi$ be a closed simple polygon with $n \ge 3$ vertices, given with a triangulation by diagonals (no Steiner points; two triangles share nothing, a vertex, or a whole diagonal) and the adjacency of its triangles, and let $s \in \Pi$ be given with a triangle containing it (any incident triangle if $s$ lies on a diagonal or at a vertex). For every $p \in \Pi$ the Euclidean shortest path $\pi(s, p)$ inside $\Pi$ is unique, and for $p, q \in \Pi$ the intersection $\pi(s, p) \cap \pi(s, q)$ is a common initial subpath of both; hence the union of the paths $\pi(s, v)$ over the vertices $v$ of $\Pi$ is a tree rooted at $s$, the *shortest path tree* of $s$. It can be computed in $O(n)$ time. Consequently the following can also be computed in $O(n)$ time: the visibility polygon of $s$, i.e. the set of $p \in \Pi$ with segment $sp \subseteq \Pi$; and the shortest path map of $s$, the subdivision of $\Pi$ into $O(n)$ regions according to the last vertex of $\Pi$ (or $s$ itself) before $p$ on $\pi(s, p)$, points on region boundaries being assigned to any adjacent region.

## Expansion

The structural statements follow from uniqueness: if $\pi(s, p)$ and $\pi(s, q)$ both contain a point $x$, their parts from $s$ to $x$ are both the unique shortest path $\pi(s, x)$. The algorithm extends the funnel algorithm of Lee and Preparata from one sleeve to the whole dual tree. Starting from the triangle of $s$, it traverses the dual tree depth first and maintains, for the diagonal through which a triangle is entered, the funnel of shortest paths from $s$ to the diagonal's endpoints. Entering a triangle with new vertex $v$ through diagonal $ab$ with funnel $\mathcal{F}$, it finds the vertex $w$ of $\mathcal{F}$ where the tangent from $v$ touches (the parent of $v$ in the tree) and splits $\mathcal{F}$ at $w$ into the funnels of $av$ and $vb$.

The funnel chains are stored in finger search trees, so a split at $w$ costs $O(1 + \log \min(i, j))$ where $i$ and $j$ are the sizes of the two parts; the recurrence for splitting costs with this logarithm of the smaller part solves to $O(n)$ in total. The visibility polygon is read off from the tree (the children of $s$ and the extensions of tree edges beyond reflex vertices), and the shortest path map is obtained by extending, for each tree edge $uw$ with $w$ a reflex vertex, the ray beyond $w$ until it hits $\partial \Pi$, again in linear total time.

Key unstated prerequisites needed before this node is ready for formalization:

- The funnel lemma for shortest paths in a triangulated simple polygon
- Uniqueness of shortest paths in a simple polygon and the resulting tree structure
- Finger search trees and the amortized analysis of splits charged to the smaller part
- Visibility polygons and shortest path maps derived from the shortest path tree

## Depends on

- [Diagonals and triangulations of a simple polygon](../../../computational-geometry/polygons-and-triangulations/diagonals-and-triangulations-of-a-simple-polygon.md)
- [The dual of a polygon triangulation is a tree](../../../computational-geometry/polygons-and-triangulations/the-dual-of-a-polygon-triangulation-is-a-tree.md)
- [Chazelle's linear-time polygon triangulation](../../../computational-geometry/polygons-and-triangulations/chazelle-s-linear-time-polygon-triangulation.md)
- [Lee–Preparata funnel algorithm for shortest paths in a polygon](lee-preparata-funnel-shortest-path.md)

## Proof depends on

- [Diagonals and triangulations of a simple polygon](../../../computational-geometry/polygons-and-triangulations/diagonals-and-triangulations-of-a-simple-polygon.md)
- [The dual of a polygon triangulation is a tree](../../../computational-geometry/polygons-and-triangulations/the-dual-of-a-polygon-triangulation-is-a-tree.md)
- [Chazelle's linear-time polygon triangulation](../../../computational-geometry/polygons-and-triangulations/chazelle-s-linear-time-polygon-triangulation.md)
- [Lee–Preparata funnel algorithm for shortest paths in a polygon](lee-preparata-funnel-shortest-path.md)

## Sources

- L. J. Guibas, J. Hershberger, D. Leven, M. Sharir and R. E. Tarjan, "Linear-time algorithms for visibility and shortest path problems inside triangulated simple polygons", *Algorithmica* 2 (1987), 209–233, [https://doi.org/10.1007/bf01840360](https://doi.org/10.1007/bf01840360) (main theorems on shortest path trees, visibility polygons and shortest path maps).
