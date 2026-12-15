# Goods outside a tight set keep an equality edge

In the setting of [equality subgraph and flow network of a price vector](equality-subgraph-and-flow-network-of-a-price-vector.md), let $p > 0$ satisfy the Invariant, and let $S \subseteq A$ be maximal under inclusion among the sets with $m(S) = m(\Gamma(S))$.

**Theorem.** Every good $j \in A \setminus S$ is adjacent in $G(p)$ to some buyer in $B \setminus \Gamma(S)$.

**Proof.** By [the Invariant is a Hall condition](the-invariant-is-a-hall-condition.md), $m(S') \le m(\Gamma(S'))$ for every $S' \subseteq A$. Let $j \in A \setminus S$, and suppose every buyer adjacent to $j$ lies in $\Gamma(S)$. Then $\Gamma(S \cup \{j\}) = \Gamma(S)$, and since $p_j > 0$,

$$m(S \cup \{j\}) = m(S) + p_j > m(S) = m(\Gamma(S)) = m(\Gamma(S \cup \{j\})),$$

which contradicts the Hall condition for $S \cup \{j\}$. ∎

## Depends on

- [Equality subgraph and flow network of a price vector](equality-subgraph-and-flow-network-of-a-price-vector.md)

## Proof depends on

- [The Invariant is a Hall condition](the-invariant-is-a-hall-condition.md)

## Sources

- N. R. Devanur, C. H. Papadimitriou, A. Saberi and V. V. Vazirani, "Market equilibrium via a primal–dual algorithm for a convex program", *Journal of the ACM* 55(5), Article 22, 2008, <https://doi.org/10.1145/1411509.1411512>: Section 5, the tight set and Lemma 5.2 with its proof. Locators are to the published article, read from the copy on the fourth author's university page, page 22:9.
