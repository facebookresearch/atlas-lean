# Shortest path maps from a triangulation of the free space

Let $\mathcal P$ be $h$ pairwise disjoint polygonal obstacles with $n$ vertices in total and $s$ a source, in general position, as in [Shortest path maps among polygonal obstacles](shortest-path-maps-among-polygonal-obstacles.md). Suppose that a triangulation of the free space (Wang's $\operatorname{Tri}(\mathcal P)$, §4.1) is supplied as part of the input. Then:

- *building the map*: the shortest path map $\operatorname{SPM}(s)$ can be constructed in $O(n + h \log h)$ time and $O(n)$ space;
- *answering a query in the map*: after a point-location structure is built on $\operatorname{SPM}(s)$ in $O(n)$ additional time, for a query point $t$ in the free space, $d(s, t)$ is computed in $O(\log n)$ time, and a shortest $s$–$t$ path with $k$ edges is reported in $O(k)$ additional time after the point location, $O(\log n + k)$ in total.

The time bound for building the map does not include computing the triangulation (Wang).

## Depends on

- [Shortest path maps among polygonal obstacles](shortest-path-maps-among-polygonal-obstacles.md)

## Remarks

TOPP 21 asks for shortest paths among $h$ obstacles with $n$ vertices in total in $O(n + h \log h)$ time and $O(n)$ space, and names Wang's algorithm as the solution (Statement and Status/Conjectures). Wang's bound supposes that the triangulation is supplied. With the time of the triangulation algorithm that Wang cites included, the total is $O(n + h \log^{1+\epsilon} h)$ for any constant $\epsilon > 0$; Wang leaves open whether the free space can be triangulated in $O(n + h \log h)$ time (§1.1). The time bound $O(n + h \log h)$ is optimal, since $\Omega(n + h \log h)$ is a lower bound on the running time, and so is the space bound (Abstract).

## Sources

- H. Wang, "A new algorithm for Euclidean shortest paths in the plane", *Journal of the ACM* (2023), doi:[10.1145/3580475](https://doi.org/10.1145/3580475); preliminary version in *Proceedings of the 53rd Annual ACM Symposium on Theory of Computing* (STOC 2021); full version arXiv:2102.12589v1, <https://arxiv.org/abs/2102.12589v1>: Theorem 1 and the paragraph after it (§4.5), §4.1, §1.1 and the Abstract.
- [The Open Problems Project, problem 21](https://topp.openproblem.net/p21), source file `Problems/P.000021` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): Statement, Status/Conjectures and Partial and Related Results.
