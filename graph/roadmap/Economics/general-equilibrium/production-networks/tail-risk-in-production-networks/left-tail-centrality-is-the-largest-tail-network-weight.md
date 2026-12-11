# Left-tail centrality is the largest tail-network weight

In the setting of [the tail slope of GDP is a minimum over tail networks](tail-gdp-slope-is-a-minimum-over-tail-networks.md), with $\sigma_i < 1$ for every $i$ and the vectors $D_M^{\top} = \beta^{\top}(I - \alpha M)^{-1}$ of the tail networks $M$, let $\gamma^L_i$ be the left-tail centrality of [left-tail and right-tail centrality](tail-centralities.md).

**Theorem.** For every unit $i$,

$$\gamma^L_i = \max_M D_{M,i},$$

the maximum over all tail networks of the $i$-th coordinate of $D_M$.

**Proof.** By [tail centralities are slopes of GDP asymptotes](tail-centralities-are-slopes-of-gdp-asymptotes.md) and [the tail slope of GDP is a minimum over tail networks](tail-gdp-slope-is-a-minimum-over-tail-networks.md),

$$\gamma^L_i = -\lambda(-e_i) = -\min_M D_M^{\top}(-e_i) = -\min_M\bigl(-D_{M,i}\bigr) = \max_M D_{M,i}.$$

∎

## Depends on

- [The tail slope of GDP is a minimum over tail networks](tail-gdp-slope-is-a-minimum-over-tail-networks.md)
- [Left-tail and right-tail centrality](tail-centralities.md)

## Proof depends on

- [Tail centralities are slopes of GDP asymptotes](tail-centralities-are-slopes-of-gdp-asymptotes.md)
- [The tail slope of GDP is a minimum over tail networks](tail-gdp-slope-is-a-minimum-over-tail-networks.md)

## Sources

- I. Dew-Becker, "Tail risk in production networks", *Econometrica* 91(6):2089–2123, 2023, <https://doi.org/10.3982/ECTA21064>: Section 5.1.1, Corollary 2, equation (19). Locators are to the published article: page 2102.
