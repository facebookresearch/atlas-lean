# The Invariant is a Hall condition

In the setting of [equality subgraph and flow network of a price vector](equality-subgraph-and-flow-network-of-a-price-vector.md), with prices $p > 0$:

**Theorem.** $p$ satisfies the Invariant if and only if $m(S) \le m(\Gamma(S))$ for every $S \subseteq A$.

**Proof.** The cut separating $\{s\}$ has capacity $m(A)$, so the Invariant says that every $s$–$t$ cut has capacity at least $m(A)$. A cut is determined by the goods $A_1 \subseteq A$ and buyers $B_1 \subseteq B$ on the source side; write $A_2 = A \setminus A_1$ and $B_2 = B \setminus B_1$. Its capacity is infinite if some edge of $G(p)$ joins $A_1$ to $B_2$, and otherwise equals $m(A_2) + m(B_1)$.

Suppose $m(S) \le m(\Gamma(S))$ for all $S$. A cut of finite capacity has $\Gamma(A_1) \subseteq B_1$, so its capacity is

$$m(A_2) + m(B_1) \ge m(A_2) + m(\Gamma(A_1)) \ge m(A_2) + m(A_1) = m(A).$$

Conversely, suppose the Invariant holds and let $S \subseteq A$. The cut with $A_1 = S$ and $B_1 = \Gamma(S)$ has finite capacity $m(A \setminus S) + m(\Gamma(S))$, which is at least $m(A)$, so $m(\Gamma(S)) \ge m(S)$. ∎

## Depends on

- [Equality subgraph and flow network of a price vector](equality-subgraph-and-flow-network-of-a-price-vector.md)

## Proof depends on

None.

## Sources

- N. R. Devanur, C. H. Papadimitriou, A. Saberi and V. V. Vazirani, "Market equilibrium via a primal–dual algorithm for a convex program", *Journal of the ACM* 55(5), Article 22, 2008, <https://doi.org/10.1145/1411509.1411512>: Section 5, Lemma 5.1 and its proof by cuts. Locators are to the published article, read from the copy on the fourth author's university page, page 22:9.
