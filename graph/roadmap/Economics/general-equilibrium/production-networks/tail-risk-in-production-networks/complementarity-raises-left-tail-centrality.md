# Complementarity downstream raises left-tail centrality

Take the [nested CES production network economy](nested-ces-production-network-economy.md). Unit $k$ is *directly downstream* of unit $i$ if $A_{k,i} > 0$, and *downstream* of $i$ if there are units $i = k_0, k_1, \dots, k_n = k$ with $n \ge 1$ and each $k_{m}$ directly downstream of $k_{m-1}$. Let $\gamma^L_i$ and $\gamma^R_i$ be the tail centralities of [left-tail and right-tail centrality](tail-centralities.md).

**Theorem.** Let $j$ be downstream of $i$ with $\sigma_j > 1$, and change only $\sigma_j$, to a value below $1$. Then $\gamma^L_i$ weakly increases and $\gamma^R_i$ weakly decreases.

**Proof.** The operators $f$ and $f'$ of the two economies in [the tail-network recursion has a unique solution](tail-network-recursion-has-a-unique-solution.md) differ only in coordinate $j$, where

$$f'_j(\psi) = \max_{l \in S_j}\psi_l \ge \min_{l \in S_j}\psi_l = f_j(\psi).$$

By [larger recursion operators give larger slopes](larger-recursion-operators-give-larger-slopes.md), $\varphi'(\theta) \ge \varphi(\theta)$ for every $\theta$. By [tail centralities are slopes of GDP asymptotes](tail-centralities-are-slopes-of-gdp-asymptotes.md),

$$\gamma^L_i = -\lambda(-e_i) = \beta^{\top}\varphi(-e_i), \qquad \gamma^R_i = \lambda(e_i) = -\beta^{\top}\varphi(e_i),$$

and the same in the new economy. Since $\beta \ge 0$, $\beta^{\top}\varphi'(-e_i) \ge \beta^{\top}\varphi(-e_i)$ and $-\beta^{\top}\varphi'(e_i) \le -\beta^{\top}\varphi(e_i)$. ∎

## Depends on

- [Nested CES production network economy](nested-ces-production-network-economy.md)
- [Left-tail and right-tail centrality](tail-centralities.md)

## Proof depends on

- [The tail-network recursion has a unique solution](tail-network-recursion-has-a-unique-solution.md)
- [Larger recursion operators give larger slopes](larger-recursion-operators-give-larger-slopes.md)
- [Tail centralities are slopes of GDP asymptotes](tail-centralities-are-slopes-of-gdp-asymptotes.md)

## Sources

- I. Dew-Becker, "Tail risk in production networks", *Econometrica* 91(6):2089–2123, 2023, <https://doi.org/10.3982/ECTA21064>: Section 4.1, the definition of downstream units and Proposition 1, and Appendix A.2. Locators are to the published article: pages 2099 and 2118.
