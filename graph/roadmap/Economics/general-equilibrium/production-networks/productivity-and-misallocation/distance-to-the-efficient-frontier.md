# Distance to the efficient frontier

In a nested-CES [production network with markups](production-network-with-markups.md), let $Y(A, \mu)$ be equilibrium output. The *distance to the frontier* is $\mathcal L = \log(Y(A, 1)/Y(A, \mu))$, the loss relative to the equilibrium without markups.

**Theorem.** For markups $\mu_k = \exp(\Delta \log \mu_k)$, up to terms of third order in $\Delta \log \mu$,

$$\mathcal L = \frac12 \sum_j \lambda_j \theta_j \operatorname{Var}_{\Omega^{(j)}}\Bigl(\sum_k \Psi_{(k)} \Delta \log \mu_k\Bigr) + \frac12 \sum_j \lambda_j \theta_j \operatorname{Cov}_{\Omega^{(j)}}\Bigl(\sum_g \Psi_{(g)} \Delta \log \Lambda_g,\ \sum_l \Psi_{(l)} \Delta \log \mu_l\Bigr),$$

where

$$\Delta \log \Lambda_g = \sum_k (\partial \log \Lambda_g/\partial \log \mu_k)\, \Delta \log \mu_k,$$

computed from [factor shares after productivity and markup shocks](factor-shares-after-productivity-and-markup-shocks.md) at the efficient equilibrium. The weights $\lambda$, $\Omega$ and $\Psi$ are those of the efficient equilibrium. With a single factor the second line vanishes.

## Depends on

- [Production network with markups](production-network-with-markups.md)
- [Factor shares after productivity and markup shocks](factor-shares-after-productivity-and-markup-shocks.md)

## Proof depends on

- [Hulten's theorem at an efficient equilibrium](hulten-s-theorem-at-an-efficient-equilibrium.md)

## Proof sketch

A proof must:

- expand $\log Y(A, \mu)$ to second order in $\log \mu$ around $\mu = 1$, where [Hulten's theorem at an efficient equilibrium](hulten-s-theorem-at-an-efficient-equilibrium.md) makes the first-order term vanish;
- compute the Hessian from the markup system, at the efficient equilibrium where $\tilde\Omega = \Omega$ and $\tilde\Psi = \Psi$;
- state the smoothness hypotheses and the form of the third-order remainder;
- explain why the source allows evaluating the factor-share responses at either equilibrium to this order, and why the single-factor case drops the second line.

## Sources

- D. R. Baqaee and E. Farhi, "Productivity and misallocation in general equilibrium", *The Quarterly Journal of Economics* 135(1):105–163, 2020, <https://doi.org/10.1093/qje/qjz030>: Section 5.1, the distance to the frontier and Proposition 5, equations (17)–(18). Locators are to NBER Working Paper 24007, revised October 2020. Pages 32–33.
