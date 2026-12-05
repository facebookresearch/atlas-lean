# Tutte–Berge maximum matching formula

The maximum cardinality of a matching in any finite simple graph equals half the minimum over all vertex subsets $U$ of $|V| + |U| - \operatorname{odd}(G - U)$, where $\operatorname{odd}(G - U)$ counts connected components of odd order.

Let $G = (V, E)$ be a finite simple undirected graph, let $\nu(G)$ denote the maximum number of edges in a matching of $G$, and for any $U \subseteq V$ let $\operatorname{odd}(G - U)$ denote the number of connected components of the induced subgraph $G[V \setminus U]$ that have an odd number of vertices. Then

$$
\nu(G) = \frac{1}{2} \min_{U \subseteq V} \bigl( |V| + |U| - \operatorname{odd}(G - U) \bigr).
$$

Equivalently, the minimum number of vertices left exposed by a matching of $G$ equals $\max_{U \subseteq V} (\operatorname{odd}(G - U) - |U|)$. Setting $\nu(G) = |V|/2$ recovers Tutte's 1-factor theorem (a perfect matching exists if and only if $\operatorname{odd}(G - U) \le |U|$ for all $U \subseteq V$).

## Proof idea

For weak duality, every odd component of $G - U$ has at least one vertex either exposed by a matching $M$ or matched to a vertex in $U$, so at least $\operatorname{odd}(G - U) - |U|$ vertices are exposed by $M$, giving $2|M| \le |V| + |U| - \operatorname{odd}(G - U)$. For equality (Lovász's inductive proof), induct on $|V|$ (base $|V| = 0$ is immediate with $U = \emptyset$). If some vertex $v \in V$ is covered by every maximum matching of $G$, then $\nu(G - v) = \nu(G) - 1$; applying the induction hypothesis to $G - v$ produces $U' \subseteq V \setminus \{v\}$ with $\operatorname{odd}((G - v) - U') - |U'| = |V| - 2\nu(G) + 1$, so $U = U' \cup \{v\}$ attains $\operatorname{odd}(G - U) - |U| = |V| - 2\nu(G)$. Otherwise every vertex of $G$ is missed by at least one maximum matching. Then in each connected component $K$ of $G$, Gallai's lemma shows that every maximum matching leaves exactly one vertex of $K$ exposed (if a maximum matching $M$ left two distinct vertices exposed, pick a pair $x, y$ at minimum distance in $K$, which are nonadjacent by maximality of $M$, pick an interior vertex $z$ on a shortest $x$–$y$ path, and choose a maximum matching $M'$ missing $z$ that maximizes $|M \cap M'|$; by minimality of the distance, $M'$ must cover both $x$ and $y$, and the alternating component of $M \triangle M'$ starting at $x$ either yields an $M$-augmenting path or allows swapping along it to increase $|M \cap M'|$, contradicting the choice of $M$ or $M'$). Hence every component $K$ is odd with $\nu(K) = (|K| - 1)/2$, so $U = \emptyset$ attains equality.

## Depends on

- [Matching Num](../endpoint-deletion-in-matchings/matching-num.md)

## Proof depends on

- [Matching Num](../endpoint-deletion-in-matchings/matching-num.md)
- [Berge's lemma](../berge-s-lemma/berge.md)

## Sources

- W. T. Tutte, "The factorization of linear graphs", *Journal of the London Mathematical Society* s1-22(2) (1947), 107–111, <https://doi.org/10.1112/jlms/s1-22.2.107>
- C. Berge, "Sur le couplage maximum d'un graphe", *Comptes Rendus Hebdomadaires des Séances de l'Académie des Sciences* 247 (1958), 258–259, <https://gallica.bnf.fr/ark:/12148/bpt6k762d/f262.item>
- L. Lovász and M. D. Plummer, *Matching Theory*, Annals of Discrete Mathematics 29, North-Holland, 1986 (reprinted AMS Chelsea, 2009), Ch. 3 (§3.1), <https://doi.org/10.1090/chel/367>
- A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Vol. A, Algorithms and Combinatorics 24, Springer, 2003, Ch. 24 (§24.1), <https://link.springer.com/book/9783540443896>
