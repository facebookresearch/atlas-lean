# Misallocation examples with two factors and two elasticities

Both are nested-CES [production networks with markups](../productivity-and-misallocation/production-network-with-markups.md). The networks are read from the source's Figures 12 and 13, with arrows from supplier to user.

**Theorem.**

1. *Two factors.* Producers $1$ and $2$ produce linearly from labor $L$, producer $3$ from a second factor $K$, and the household aggregates the three goods with a CES of elasticity $\theta_0$. Then $\lambda_i = \tilde\lambda_i$, and

    $$\frac{\partial\log Y}{\partial\log A_i} = \lambda_i + \lambda_i(\theta_0 - 1)\Bigl(1 - \frac{\mu_i^{-1}}{\frac{\lambda_1}{\lambda_1 + \lambda_2}\mu_1^{-1} + \frac{\lambda_2}{\lambda_1 + \lambda_2}\mu_2^{-1}}\Bigr) \quad (i = 1, 2), \qquad \frac{\partial\log Y}{\partial\log A_3} = \lambda_3.$$

2. *Two elasticities.* Producers $2$, $3$ and $4$ produce linearly from labor, the only factor. Producer $1$ aggregates goods $3$ and $4$ with a CES of elasticity $\theta_1$ and weights $\omega_{13}, \omega_{14}$, and the household aggregates goods $1$ and $2$ with a CES of elasticity $\theta_0$ and expenditure shares $b_1, b_2$. Then

    $$\frac{\partial\log Y}{\partial\log A_1} = b_1 - \frac{1}{\Lambda_L}(\theta_0 - 1)\bigl[b_1\mu_1^{-1}(\omega_{13}\mu_3^{-1} + \omega_{14}\mu_4^{-1}) - b_1\Lambda_L\bigr],$$

    and $\partial\log Y/\partial\log A_3$ equals

    $$\tilde\lambda_3 - \frac{1}{\Lambda_L}\Bigl((\theta_0 - 1)\bigl[b_1\omega_{13}\mu_1^{-1}(\omega_{13}\mu_3^{-1} + \omega_{14}\mu_4^{-1}) - \omega_{13}b_1\Lambda_L\bigr] + (\theta_1 - 1)\mu_1^{-1}\lambda_1\bigl[\omega_{13}\mu_3^{-1} - \omega_{13}(\omega_{13}\mu_3^{-1} + \omega_{14}\mu_4^{-1})\bigr]\Bigr).$$

## Depends on

- [Production network with markups](../productivity-and-misallocation/production-network-with-markups.md)

## Proof depends on

- [Factor shares after productivity and markup shocks](../productivity-and-misallocation/factor-shares-after-productivity-and-markup-shocks.md)
- [Aggregation with markups](../productivity-and-misallocation/aggregation-with-markups.md)

## Proof sketch

A proof must compute $\Omega$, $\tilde\Omega$, $\Psi$, $\tilde\Psi$ and the factor shares of each network.

- *Two-factor network:* solve the two-factor system of factor shares after productivity and markup shocks, in which only the household's covariance terms appear, and insert the result into [aggregation with markups](../productivity-and-misallocation/aggregation-with-markups.md).
- *Two-elasticity network:* apply the single-factor system with the two covariance terms of producers $0$ and $1$, and check the source's grouping of the $\theta_0$ bracket.

## Sources

- D. R. Baqaee and E. Farhi, "Productivity and misallocation in general equilibrium", *The Quarterly Journal of Economics* 135(1):105–163, 2020, <https://doi.org/10.1093/qje/qjz030>: Appendix K, Examples K.1 and K.2 with Figures 12 and 13, read from the rendered pages, and equation (107). Locators are to NBER Working Paper 24007, revised October 2020. Pages 92–93.
