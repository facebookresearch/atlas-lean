# Endogenous productivities and wedges

In a [production network with markups](production-network-with-markups.md), suppose equilibrium output $Y$ and the factor income shares $\Lambda_f$ are differentiable as functions of $(\log A, \log \mu)$ near a point, as in [aggregation with markups](aggregation-with-markups.md). Let $Z$ be a real parameter, and let $Z \mapsto A(Z)$ and $Z \mapsto \mu(Z)$ be differentiable with positive values, passing through that point at $Z_0$.

**Theorem.** At $Z_0$, along $Z \mapsto (A(Z), \mu(Z))$,

$$\frac{d \log Y}{d Z} = \sum_k \frac{\partial \log Y}{\partial \log A_k}\, \frac{d \log A_k}{d Z} + \sum_k \frac{\partial \log Y}{\partial \log \mu_k}\, \frac{d \log \mu_k}{d Z},$$

and

$$\frac{d \log Y}{d Z} = \tilde\lambda^{\top}\frac{d \log A}{d Z} - \tilde\lambda^{\top}\frac{d \log \mu}{d Z} - \tilde\Lambda^{\top}\frac{d \log \Lambda}{d Z}.$$

**Proof.**

- *First identity.* Write $Y$ as a differentiable function of $(\log A, \log \mu)$, composed with the differentiable map $Z \mapsto (\log A(Z), \log \mu(Z))$, and apply the chain rule.
- *Second identity.* Substitute the two formulas of [aggregation with markups](aggregation-with-markups.md) into the first identity. The terms $\tilde\lambda_k$ give $\tilde\lambda^{\top} d\log A/dZ - \tilde\lambda^{\top} d\log\mu/dZ$. The remaining terms are

    $$-\sum_f \tilde\Lambda_f \Bigl(\sum_k \frac{\partial \log \Lambda_f}{\partial \log A_k}\frac{d \log A_k}{dZ} + \sum_k \frac{\partial \log \Lambda_f}{\partial \log \mu_k}\frac{d\log\mu_k}{dZ}\Bigr),$$

    which is $-\tilde\Lambda^{\top} d\log\Lambda/dZ$ by the chain rule for each $\Lambda_f$. ∎

The ex-ante partial derivatives come from [factor shares after productivity and markup shocks](factor-shares-after-productivity-and-markup-shocks.md).

## Depends on

- [Production network with markups](production-network-with-markups.md)

## Proof depends on

- [Aggregation with markups](aggregation-with-markups.md)

## Sources

- D. R. Baqaee and E. Farhi, "Productivity and misallocation in general equilibrium", *The Quarterly Journal of Economics* 135(1):105–163, 2020, <https://doi.org/10.1093/qje/qjz030>: Section 4.4 (endogenous productivities and wedges), equations (15)–(16). Locators are to NBER Working Paper 24007, revised October 2020. Pages 31–32.
