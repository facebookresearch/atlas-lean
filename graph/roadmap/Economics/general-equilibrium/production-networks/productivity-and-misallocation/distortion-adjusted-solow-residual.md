# Distortion-adjusted Solow residual

In a [production network with markups](production-network-with-markups.md), let the factor supplies $L_f$ change too. Write $\Delta$ for the change between two dates, with all weights evaluated at the earlier date.

**Theorem.** To first order, the change in aggregate TFP, measured by the *distortion-adjusted Solow residual*, splits into pure technology and allocative efficiency:

$$\Delta \log Y - \tilde\Lambda^{\top} \Delta \log L = \tilde\lambda^{\top} \Delta \log A - \tilde\lambda^{\top} \Delta \log \mu - \tilde\Lambda^{\top} \Delta \log \Lambda + o\bigl(\|(\Delta \log A, \Delta \log \mu, \Delta \log L)\|\bigr).$$

## Depends on

- [Production network with markups](production-network-with-markups.md)

## Proof depends on

- [Aggregation with markups](aggregation-with-markups.md)

## Proof sketch

A proof must extend [aggregation with markups](aggregation-with-markups.md) to factor-supply shocks, treating a change in $L_f$ as a productivity shock to the endowment producer $f$, whose cost-based Domar weight is $\tilde\Lambda_f$. It then has to differentiate output jointly in $(\log A, \log \mu, \log L)$, state the differentiability this needs, and express the first-order remainder.

## Sources

- D. R. Baqaee and E. Farhi, "Productivity and misallocation in general equilibrium", *The Quarterly Journal of Economics* 135(1):105–163, 2020, <https://doi.org/10.1093/qje/qjz030>: Section 3.1, Proposition 1 (distortion-adjusted Solow residual and decomposition). Locators are to NBER Working Paper 24007, revised October 2020. Pages 21–22.
