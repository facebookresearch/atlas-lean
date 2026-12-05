# Edmonds' blossom contraction theorem

Contracting an $M$-blossom $B$ in a finite simple graph preserves the existence of an $M$-augmenting path: the original graph has an $M$-augmenting path if and only if the contracted graph $G / B$ has an $(M / B)$-augmenting path.

Let $G = (V, E)$ be a finite simple undirected graph, let $M$ be a matching in $G$, and let $B$ be an $M$-blossom with stem $P$ from an $M$-exposed vertex $r$ to the base $b$ of $B$. Let $G / B$ and $M / B$ denote the contracted graph and contracted matching. Then

$$
G \text{ contains an } M\text{-augmenting path} \iff G / B \text{ contains an } (M / B)\text{-augmenting path}.
$$

Furthermore, any $(M / B)$-augmenting path in $G / B$ can be expanded in linear time into an $M$-augmenting path in $G$.

## Proof idea

First replace $M$ by $M' = M \triangle E(P)$, which has the same cardinality as $M$, leaves $b$ exposed (eliminating the stem), and preserves the existence of an augmenting path by Berge's lemma; in $G / B$ the contracted matching $M' / B = (M / B) \triangle E(P / B)$ has the same cardinality as $M / B$, so by Berge's lemma $G / B$ has an $(M' / B)$-augmenting path if and only if it has an $(M / B)$-augmenting path. With $b$ exposed, if $Q'$ is an $(M' / B)$-augmenting path in $G / B$, then either $Q'$ avoids $v_B$ (so $Q'$ is already an $M'$-augmenting path in $G$), or $v_B$ is an endpoint of $Q'$ entering $B$ at some vertex $w \in V(B)$ via a non-matching edge; because $B$ is an odd cycle whose only exposed vertex is $b$, one of the two paths in $B$ from $w$ to $b$ is an even-length $M'$-alternating path starting with a matching edge, lifting $Q'$ to an $M'$-augmenting path in $G$. Conversely, if $G$ has an $M'$-augmenting path $Q$, then either $Q$ is disjoint from $V(B)$ (so $Q$ projects verbatim to an $(M' / B)$-augmenting path in $G / B$), or $Q$ meets $V(B)$; since $b$ is the only $M'$-exposed vertex in $V(B)$, at least one endpoint of $Q$ lies outside $V(B)$, and truncating $Q$ at its first entry into $V(B)$ projects to an $(M' / B)$-augmenting path in $G / B$ ending at the exposed vertex $v_B$.

## Depends on

- [Alternating forests and blossoms](alternating-forest-and-blossom.md)
- [Augmenting path](../berge-s-lemma/is-augmenting-walk.md)

## Proof depends on

- [Alternating forests and blossoms](alternating-forest-and-blossom.md)
- [Berge's lemma](../berge-s-lemma/berge.md)

## Sources

- J. Edmonds, "Paths, trees, and flowers", *Canadian Journal of Mathematics* 17 (1965), 449–467, Theorem 4.13, <https://doi.org/10.4153/CJM-1965-045-4>
- A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Vol. A, Algorithms and Combinatorics 24, Springer, 2003, §24.2, Theorem 24.3, <https://link.springer.com/book/9783540443896>
