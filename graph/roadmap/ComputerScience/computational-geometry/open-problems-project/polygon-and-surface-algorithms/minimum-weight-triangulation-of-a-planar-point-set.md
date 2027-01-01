# Minimum-weight triangulation of a planar point set

Let $S\subseteq\mathbb{R}^2$ be a finite set not contained in a line. A straight-line triangulation $T$ of $S$ is a finite collection of closed nondegenerate triangles whose union is the convex hull of $S$. The set of all triangle vertices is exactly $S$, and any two distinct triangles are disjoint or meet in a common vertex or a whole common edge.

Let $E(T)$ be the set of unordered pairs $\{p,q\}$ of endpoints of the triangle sides. The weight of $T$ is

$$
w(T)=\sum_{\{p,q\}\in E(T)}\lVert p-q\rVert_2,
$$

where $\lVert p-q\rVert_2$ is the Euclidean distance between $p$ and $q$. Both boundary and interior edges count, and a shared edge counts only once. A minimum-weight triangulation is a triangulation $T$ such that $w(T)\leq w(T')$ for every straight-line triangulation $T'$ of $S$.

## Depends on

- [Convex hull of a finite planar point set](../../convex-hull-algorithms/convex-hull-of-a-finite-planar-point-set.md)

## Sources

- Joseph O’Rourke, [*Problem 1: Minimum Weight Triangulation*](https://topp.openproblem.net/p1), The Open Problems Project (entry revised 2006), “Statement” for the objective and “Partial and Related Results” for the distinction from Steiner triangulations.
- Wolfgang Mulzer and Günter Rote, [*Minimum-Weight Triangulation is NP-hard*](https://doi.org/10.1145/1346330.1346336) (2008), [revised technical report](https://arxiv.org/pdf/cs/0601002), §1.1 and Figure 1, p. 2.
