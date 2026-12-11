# A new input of a complementary unit raises left-tail centralities

Take the [nested CES production network economy](nested-ces-production-network-economy.md) and a unit $i$ with $\sigma_i < 1$ and a good $j \notin S_i$, where $S_i = \{l : A_{i,l} > 0\}$. Change only row $i$ of the input weights, to weights with $\sum_l A_{i,l} = 1$ whose set of inputs is $S_i \cup \{j\}$. Let $\gamma^L_k$ and $\gamma^R_k$ be the tail centralities of [left-tail and right-tail centrality](tail-centralities.md).

**Theorem.** For every unit $k$, $\gamma^L_k$ weakly increases and $\gamma^R_k$ weakly decreases.

**Proof.** The operators $f$ and $f'$ of the two economies in [the tail-network recursion has a unique solution](tail-network-recursion-has-a-unique-solution.md) differ only in coordinate $i$, since the other rows of the weights are unchanged, and there

$$f'_i(\psi) = \max_{l \in S_i \cup \{j\}}\psi_l \ge \max_{l \in S_i}\psi_l = f_i(\psi).$$

By [larger recursion operators give larger slopes](larger-recursion-operators-give-larger-slopes.md), $\varphi'(\theta) \ge \varphi(\theta)$ for every $\theta$. By [tail centralities are slopes of GDP asymptotes](tail-centralities-are-slopes-of-gdp-asymptotes.md), $\gamma^L_k = \beta^{\top}\varphi(-e_k)$ and $\gamma^R_k = -\beta^{\top}\varphi(e_k)$ in both economies, and $\beta \ge 0$ gives the two inequalities. ∎

## Depends on

- [Nested CES production network economy](nested-ces-production-network-economy.md)
- [Left-tail and right-tail centrality](tail-centralities.md)

## Proof depends on

- [The tail-network recursion has a unique solution](tail-network-recursion-has-a-unique-solution.md)
- [Larger recursion operators give larger slopes](larger-recursion-operators-give-larger-slopes.md)
- [Tail centralities are slopes of GDP asymptotes](tail-centralities-are-slopes-of-gdp-asymptotes.md)

## Sources

- I. Dew-Becker, "Tail risk in production networks", *Econometrica* 91(6):2089–2123, 2023, <https://doi.org/10.3982/ECTA21064>: Section 4.1, Proposition 2, and Appendix A.2, the case $\sigma_i < 1$ with the comparison (48). Locators are to the published article: pages 2099 and 2118.
