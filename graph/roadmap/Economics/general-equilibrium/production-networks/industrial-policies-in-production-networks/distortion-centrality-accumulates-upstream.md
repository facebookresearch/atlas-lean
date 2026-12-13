# Distortion centrality accumulates upstream

In a [distorted equilibrium](distorted-equilibrium.md) with every $Q_i > 0$, let $\delta = WL/Y$ and let $D$ be the matrix with entries $D_{ij} = 1 + \chi_{ij}$. Write $\circ$ for the entrywise product.

**Theorem.** For every sector $j$,

$$\xi_j = \hat\omega^F_j\,\delta + \sum_i\xi_i\,(1 + \chi_{ij})\,\hat\omega_{ij}.$$

If $I - D \circ \hat\Omega$ is invertible, then

$$\xi^{\top} = \delta\,(\hat\omega^F)^{\top}(I - D \circ \hat\Omega)^{-1}.$$

**Proof.**

- *The influence recursion.* By definition $\mu^{\top} = \beta^{\top}(I - \Sigma)^{-1}$, so $\mu_j = \beta_j + \sum_i\mu_i\sigma_{ij}$. Divide by $\gamma_j = P_jQ_j/(WL)$.
- *The final-demand term.*

    $$\beta_j/\gamma_j = \frac{P_jY_j}{Y}\cdot\frac{WL}{P_jQ_j} = \hat\omega^F_j\,\delta.$$

- *The input terms.* By [production elasticities in a distorted equilibrium](production-elasticities-in-a-distorted-equilibrium.md), $\sigma_{ij} = (1 + \chi_{ij})\omega_{ij}$. Hence

    $$\frac{\mu_i\sigma_{ij}}{\gamma_j} = \xi_i\,\frac{\gamma_i}{\gamma_j}\,(1 + \chi_{ij})\,\frac{P_jM_{ij}}{P_iQ_i} = \xi_i\,(1 + \chi_{ij})\,\frac{M_{ij}}{Q_j}.$$

In matrix form, $\xi^{\top}(I - D \circ \hat\Omega) = \delta(\hat\omega^F)^{\top}$. ∎

The source states the matrix form up to proportionality.

## Depends on

- [Distorted equilibrium](distorted-equilibrium.md)

## Proof depends on

- [Production elasticities in a distorted equilibrium](production-elasticities-in-a-distorted-equilibrium.md)

## Sources

- E. Liu, "Industrial policies in production networks", *The Quarterly Journal of Economics* 134(4):1883–1948, 2019, <https://doi.org/10.1093/qje/qjz024>: Section 5.1, Theorem 4 and equation (20), with its proof in Appendix A.9. Locators are to the working paper draft of October 2017, whose text was read; the published numbering was not checked. Pages 29–30 and 61.
