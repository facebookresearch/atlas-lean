# Horizontal and roundabout economies with markups

Both economies are [production networks with markups](production-network-with-markups.md) with one factor, labor.

**Theorem.**

1. *Horizontal economy.* Producers $i = 1, \dots, N$ produce linearly from labor, and the household aggregates their goods with a CES aggregator of elasticity $\theta_0$ and weights $\omega_{0i}$. Then $\tilde\lambda_k = \lambda_k$, and, with $\bar\mu = (\sum_i \lambda_i \mu_i^{-1})^{-1} = 1/\Lambda_L$,

    $$\frac{\partial \log Y}{\partial \log A_k} = \lambda_k - \lambda_k(\theta_0 - 1)\Bigl(\frac{\bar\mu}{\mu_k} - 1\Bigr), \qquad \frac{\partial \log Y}{\partial \log \mu_k} = \lambda_k \theta_0 \Bigl(\frac{\bar\mu}{\mu_k} - 1\Bigr).$$

2. *Roundabout economy.* A single producer combines labor and its own good with a CES technology of elasticity $\theta_0$, and charges markup $\mu = \mu_1$. Then $\tilde\lambda_1 = \mu_1/(\mu_1 - 1 + \lambda_1^{-1})$, and

    $$\frac{\partial \log Y}{\partial \log A_1} = \tilde\lambda_1 - (\theta_0 - 1)\lambda_1(\tilde\lambda_1 - 1)(\mu^{-1} - 1), \qquad \frac{\partial \log Y}{\partial \log \mu_1} = \theta_0 \lambda_1 (\tilde\lambda_1 - 1)(\mu^{-1} - 1).$$

## Depends on

- [Production network with markups](production-network-with-markups.md)

## Proof depends on

- [Aggregation with markups](aggregation-with-markups.md)

## Proof sketch

Each part needs its own derivation:

- *Horizontal economy.* Solve the equilibrium explicitly with the wage as numeraire, so $p_i = \mu_i/A_i$, and use CES demand. Compute the labor share $\Lambda_L = \sum_i \lambda_i \mu_i^{-1}$ and its derivatives in $\log A_k$ and $\log \mu_k$. Then insert them into [aggregation with markups](aggregation-with-markups.md), with $\tilde\Lambda_L = 1$, or differentiate $Y$ directly.
- *Roundabout economy.* Compute $\tilde\Psi$ for the single producer, which gives $\tilde\lambda_1$. Then compute the labor share and its derivatives from the CES input-share response.

## Sources

- D. R. Baqaee and E. Farhi, "Productivity and misallocation in general equilibrium", *The Quarterly Journal of Economics* 135(1):105–163, 2020, <https://doi.org/10.1093/qje/qjz030>: Section 2.4, the horizontal economy (equations (5)–(6)) and the roundabout economy, with Figure 1b–c. Locators are to NBER Working Paper 24007, revised October 2020. Pages 17–20.
