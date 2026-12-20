# Minimum-weight triangulation on the given vertices

Let $S$ be a finite set of points in the Euclidean plane. A triangulation $T$ of $S$ is a maximal straight-line plane graph whose vertex set is exactly $S$: no edge passes through another vertex, edges meet only at shared endpoints, and no further edge between points of $S$ can be added subject to these conditions. When $S$ is not collinear, the bounded triangular faces partition its convex hull.

The **weight** of $T$ is the sum of the Euclidean lengths of its edges, counting each edge once, including those on the boundary. Writing $E(T)$ for the edge set,

$$
w(T)=\sum_{\{p,q\}\in E(T)}\|p-q\|_2.
$$

A **minimum-weight triangulation** of $S$ is a triangulation $T$ such that $w(T)\leq w(T')$ for every triangulation $T'$ with vertex set $S$.

## Depends on

- [Triangulations of a planar point set by triangular faces](../../delaunay-triangulations/is-triangulation.md)
- [Convex hull of a finite planar point set](../../convex-hull-algorithms/convex-hull-of-a-finite-planar-point-set.md)

## Proof depends on

None.

## Sources

- W. Mulzer and G. Rote, [“Minimum-weight triangulation is NP-hard”](https://doi.org/10.1145/1346330.1346336), *Journal of the ACM* 55(2) (2008), §1, opening paragraph ([author version](https://arxiv.org/abs/cs/0601002v3)): triangulation, weight, and minimization on the given vertex set.
- [The Open Problems Project, Problem 1](https://topp.openproblem.net/p1), “Statement,” revised January 3, 2006: total edge length as the objective.
- Utrecht University, *Geometric Algorithms* (2023), [“Delaunay triangulations,” slide 6](https://ics-websites.science.uu.nl/docs/vakken/ga/2023/slides/slides9.pdf): the maximal planar subdivision on the given vertices.
