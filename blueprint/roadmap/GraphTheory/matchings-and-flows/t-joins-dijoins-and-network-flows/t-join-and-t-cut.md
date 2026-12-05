# T-joins and T-cuts

For a finite undirected graph $G = (V, E)$ and a vertex subset $T \subseteq V$ of even size in each connected component, a $T$-join is an edge set whose odd-degree vertices are exactly $T$, and a $T$-cut is an edge cut separating an odd subset of $T$ from its complement.

Let $G = (V, E)$ be a finite undirected graph and let $T \subseteq V$.

1. A **$T$-join** is an edge subset $J \subseteq E$ such that for every vertex $v \in V$, the degree $|J \cap \delta(v)|$ is odd if and only if $v \in T$. By the handshaking lemma applied to each connected component, a $T$-join exists if and only if $|T \cap V(K)|$ is even for every connected component $K$ of $G$.
2. A **$T$-cut** is an edge cut $\delta(U) = \{ e \in E : |e \cap U| = 1 \}$ defined by a vertex subset $U \subseteq V$ such that $|U \cap T|$ is odd.
3. For every $T$-join $J$ and every $T$-cut $\delta(U)$, summing $|J \cap \delta(v)| \pmod{2}$ over $v \in U$ gives $|J \cap \delta(U)| \equiv |U \cap T| \equiv 1 \pmod{2}$, so every $T$-join intersects every $T$-cut in an odd number of edges (in particular, $|J \cap \delta(U)| \ge 1$).

Special cases include $s$–$t$ paths (the inclusion-minimal $\{s, t\}$-joins for distinct $s \ne t$), perfect matchings (taking $T = V$ and $J$ of size $|V|/2$), and the duplicated edges of an Eulerian augmentation in the Chinese postman problem (taking $T$ to be the set of odd-degree vertices of $G$).

## Depends on

- [Incidence vector of a subgraph's edges](../matching-polytope/edge-incidence.md)

## Proof depends on

None.

## Sources

- J. Edmonds and E. L. Johnson, "Matching, Euler tours and the Chinese postman", *Mathematical Programming* 5 (1973), 88–124, <https://doi.org/10.1007/BF01580113>
- A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Vol. A, Algorithms and Combinatorics 24, Springer, 2003, §29.1, pp. 475–477, <https://link.springer.com/book/9783540443896>
