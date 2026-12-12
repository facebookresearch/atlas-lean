# Shortest path maps among polygonal obstacles

Let $\mathcal P$ be a set of $h$ pairwise disjoint polygonal obstacles in the plane, each the closed region bounded by a [simple polygon](../../polygons-and-triangulations/simple-polygons.md), with $n$ vertices in total. The *free space* $F$ is the plane minus the interiors of the obstacles. For $s, t \in F$, a *shortest $s$–$t$ path* is a path in $F$ from $s$ to $t$ of minimum Euclidean length, and $d(s, t)$ denotes that length.

Fix a *source* $s \in F$, counted as a degenerate obstacle, and assume general position: each obstacle vertex has a unique shortest path from $s$, and each point of $F$ has at most three shortest paths from $s$. For $t \in F$ and a shortest $s$–$t$ path $\pi$, the *anchor* of $t$ in $\pi$ is the vertex of $\pi$ adjacent to $t$. The *shortest path map* $\operatorname{SPM}(s)$ is the decomposition of $F$ into maximal regions such that all points in each region have the same anchor.

Two tasks are kept apart:

- *building the map*: given $\mathcal P$ and $s$, and possibly extra input such as a triangulation of $F$, compute $\operatorname{SPM}(s)$;
- *answering a query in the map*: given $\operatorname{SPM}(s)$, possibly after preprocessing it, and a query point $t \in F$, return $d(s, t)$, or a shortest $s$–$t$ path.

A *triangulation of the free space* is a subdivision of $F$ into triangles with pairwise disjoint interiors whose vertices are obstacle vertices, after the obstacles are enclosed in a bounding box whose part of $F$ is the part triangulated and whose corners are added as vertices.

## Depends on

- [Simple polygons](../../polygons-and-triangulations/simple-polygons.md)

## Related topics

- [Diagonals and triangulations of a simple polygon](../../polygons-and-triangulations/diagonals-and-triangulations-of-a-simple-polygon.md)

## Sources

- H. Wang, "A new algorithm for Euclidean shortest paths in the plane", *Proceedings of the 53rd Annual ACM Symposium on Theory of Computing* (STOC 2021); full version arXiv:2102.12589v1, <https://arxiv.org/abs/2102.12589v1>: §1 (the free space; shortest path maps, built for a source $s$ and used to answer shortest path queries), §2 (the anchor of $t$ in $\pi(s, t)$; "The shortest path map $\operatorname{SPM}(s)$ of $s$ is a decomposition of the free space $F$ into maximal regions such that all points in each region $R$ have the same anchor"; the general position assumption).
- [The Open Problems Project, problem 21](https://topp.openproblem.net/p21), source file `Problems/P.000021` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): Statement ($h$ obstacles in the plane with a total of $n$ vertices).
