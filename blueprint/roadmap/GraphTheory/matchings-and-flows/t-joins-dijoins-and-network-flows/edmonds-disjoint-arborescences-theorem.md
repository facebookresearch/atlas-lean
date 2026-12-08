# Edmonds' disjoint arborescences theorem

A finite directed graph with root $r$ contains $k$ pairwise arc-disjoint spanning out-arborescences rooted at $r$ if and only if every nonempty vertex subset excluding $r$ has at least $k$ entering arcs.

Let $D = (V, A)$ be a finite directed multigraph, let $r \in V$ be a root vertex, and let $k \ge 0$ be an integer. A **spanning $r$-arborescence** (or spanning out-arborescence rooted at $r$) is a spanning acyclic arc subset $B \subseteq A$ such that $r$ has in-degree $0$ and every $v \in V \setminus \{r\}$ has in-degree $1$ in $B$ (equivalently, every vertex is reachable from $r$ by a unique directed path in $B$).

Then $D$ contains $k$ pairwise arc-disjoint spanning $r$-arborescences if and only if

$$
|\delta^{\mathrm{in}}(U)| \ge k \qquad \text{for every nonempty } U \subseteq V \setminus \{r\}.
$$

Equivalently, the maximum number of pairwise arc-disjoint spanning $r$-arborescences equals $\min_U |\delta^{\mathrm{in}}(U)|$ over all nonempty $U \subseteq V \setminus \{r\}$ (taking the minimum to be $+\infty$ when $V = \{r\}$).

## Expansion

Statement prerequisites:

- [Spanning out-arborescences as rooted trees](../../../ComputerScience/graph-algorithms/spanning-trees-flows-matchings/optimum-arborescences-and-branchings/is-branching-some-iff-is-rooted-tree.md)

Proof prerequisites:

- [Spanning out-arborescences as rooted trees](../../../ComputerScience/graph-algorithms/spanning-trees-flows-matchings/optimum-arborescences-and-branchings/is-branching-some-iff-is-rooted-tree.md)

## Sources

- J. Edmonds, "Edge-disjoint branchings", in *Combinatorial Algorithms* (R. Rustin, ed.), Algorithmics Press, 1973, 91–96, Theorem 1.
- L. Lovász, "On two minimax theorems in graph", *Journal of Combinatorial Theory, Series B* 21(2) (1976), 96–103, Theorem 2, <https://doi.org/10.1016/0095-8956(76)90049-6>
- A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Vol. B, Algorithms and Combinatorics 24, Springer, 2003, §53.1, Theorem 53.1, <https://link.springer.com/book/9783540443896>
