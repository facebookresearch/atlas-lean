# The relation-count penalty query

Let $\mathcal R$ be the set of binary relation symbols $S_i$ and $R_j$ of the polynomial encoding; it contains neither $E$ nor $X$. For $P\in\mathcal R$ let $J_P$ be its number of facts in the arena and let $J=\max_{P\in\mathcal R}J_P$. Given the input multiplier $A\ge2$, take the least natural number $k$ for which $((J+1)/J)^k\ge A$.

For each $P$ let $\zeta_P$ be the $k$-fold disjoint conjunction of $P(w,v)$, then take the disjoint conjunction over $P\in\mathcal R$. Call the resulting Boolean query $\zeta_b$. Define $c_1=\zeta_b(D_{\mathrm{Arena}})$ and $c=A c_1$. In the comparison proposed in §4.7, $c$ multiplies the small query; $A$ is the input multiplier of the polynomial comparison.

## Depends on

- [Polynomial inputs to the bag-containment reduction](polynomial-input.md)
- [The ground arena for the query encoding](arena.md)
- [Disjoint conjunction multiplies Boolean query counts](disjoint-query-product.md)

## Proof depends on

## Sources

- Jerzy Marcinkowski and Mateusz Orda, [“Bag Semantics Conjunctive Query Containment. Four Small Steps Towards Undecidability”](https://doi.org/10.1145/3651604), *Proceedings of the ACM on Management of Data* 2(2), article 103 (PODS 2024). Locators refer to [arXiv:2503.18003v1](https://arxiv.org/abs/2503.18003v1), §4.5, definitions before Lemma 17.
