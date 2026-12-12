# Minimum-link paths in a polygonal domain

A *polygonal domain* $D$ with $h$ holes is a closed connected region of the plane bounded by an outer [simple polygon](../../polygons-and-triangulations/simple-polygons.md) and $h$ pairwise disjoint simple polygons inside it, the boundaries of the holes (the polygonal obstacles); its *size* $n$ is the total number of vertices of these $h + 1$ polygons. The domain consists of the outer polygon's closed region minus the interiors of the holes, so it contains the boundaries of the holes and the outer boundary.

For points $s, t \in D$, a *polygonal $s$–$t$ path in $D$* is a sequence $s = p_0, p_1, \dots, p_k = t$ of points such that each closed segment $[p_{i-1}, p_i]$ lies in $D$; its *links* are these $k$ segments. Because $D$ is closed, a link may touch and run along the boundary of a hole or the outer boundary, but it may not enter the interior of a hole. The *link distance* from $s$ to $t$ is the least $k$ for which such a path exists, and a *minimum-link path* is a path with that number of links. The quantity minimized is the number of links, not the Euclidean length of the path.

## Depends on

- [Simple polygons](../../polygons-and-triangulations/simple-polygons.md)

## Sources

- I. Kostitsyna, M. Löffler, V. Polishchuk and F. Staals, "On the complexity of minimum-link path problems", *32nd International Symposium on Computational Geometry* (SoCG 2016), LIPIcs 51, doi:[10.4230/LIPIcs.SoCG.2016.49](https://doi.org/10.4230/LIPIcs.SoCG.2016.49); full version arXiv:1603.06972v1, <https://arxiv.org/abs/1603.06972v1>: §1.1, "Problem Statement" ("Let $D$ be a closed connected $d$-dimensional polyhedral domain"; Definition 1, a "minimum-link polygonal path in $D$ between two given points $s$ and $t$", here with bends and links allowed anywhere in $D$).
- J. S. B. Mitchell, V. Polishchuk and M. Sysikaski, "Minimum-link paths revisited", *Computational Geometry: Theory and Applications* 47(6) (2014), doi:[10.1016/j.comgeo.2013.12.005](https://doi.org/10.1016/j.comgeo.2013.12.005); arXiv:1302.3091v1, <https://arxiv.org/abs/1302.3091v1>: §1 ("An instance of the problem is specified by an $n$-vertex polygonal domain $P$ with $h$ holes, and two points $s, t \in P$; the goal is to find an $s$-$t$ path with the fewest edges (links)").
- [The Open Problems Project, problem 22](https://topp.openproblem.net/p22), source file `Problems/P.000022` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): Statement (minimum-link paths among polygonal obstacles).
