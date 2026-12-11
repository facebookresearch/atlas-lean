# Exact duality with industry structure

Consider a nested-CES [production network with markups](../productivity-and-misallocation/production-network-with-markups.md) in which the firms $i$ of each industry $k$ use the same input bundle with constant returns to scale, and a competitive industry aggregates their varieties with a CES of elasticity $\xi_k$. Firm $i$ of industry $k$ has industry sales share $\delta_k(i)$, markup $\mu_k(i)$ and productivity $A_k(i)$. Define the industry markup and productivity by

$$\mu_k = \Bigl(\sum_i \frac{\delta_k(i)}{\mu_k(i)}\Bigr)^{-1}, \qquad \frac{A_k}{\bar A_k} = \frac{\mu_k}{\bar\mu_k}\Bigl(\sum_i \delta_k(i)\Bigl(\frac{\mu_k(i)/\bar\mu_k(i)}{A_k(i)/\bar A_k(i)}\Bigr)^{1 - \xi_k}\Bigr)^{-\frac{1}{1-\xi_k}},$$

where barred values are steady-state values. The *dual industry-level economy* has the industry-level input-output matrix, markups $\mu_k$ and productivities $\check A_k = A_k$, output $\check Y$ and Domar weights $\check\lambda_k$.

**Theorem.**

1. *(Exact duality.)* For any shocks to firm productivities and markups, the change $\Delta\log Y$ in the original economy equals the change $\Delta \log\check Y$ of the dual economy under the induced shocks to $(A_k, \mu_k)$.
2. *(Efficient duality.)* If $\mu_k = 1$ for every $k$, and markups move along a path $\mu_k(i)(t_k)$ that keeps $\mu_k = 1$, then

    $$\frac{d\log Y}{d\log t_k} = \check\lambda_k \frac{d\log\check A_k}{d\log t_k}, \qquad \frac{d^2\log Y}{d(\log t_k)^2} = \check\lambda_k\frac{d\log\check\lambda_k}{d\log\check A_k}\Bigl(\frac{d\log\check A_k}{d\log t_k}\Bigr)^2 + \check\lambda_k\frac{d^2\log\check A_k}{d(\log t_k)^2}.$$

## Depends on

- [Production network with markups](../productivity-and-misallocation/production-network-with-markups.md)

## Proof depends on

- [Hulten's theorem at an efficient equilibrium](../productivity-and-misallocation/hulten-s-theorem-at-an-efficient-equilibrium.md)

## Proof sketch

A proof must:

- for part 1, show that the industry CES aggregate of firms with markups and productivities has the unit cost and markup of a single producer with $(A_k, \mu_k)$: the CES price index with markup-adjusted firm prices, and the harmonic aggregation of markups from industry profits;
- then show that the industry-level equilibrium coincides;
- for part 2, apply Hulten's theorem in the dual economy, which is efficient when $\mu_k = 1$, together with the second-order formula, whose $d\log\check\lambda_k/d\log\check A_k$ comes from the efficient-economy results of the source's companion paper;
- state the regularity assumptions.

## Sources

- D. R. Baqaee and E. Farhi, "Productivity and misallocation in general equilibrium", *The Quarterly Journal of Economics* 135(1):105–163, 2020, <https://doi.org/10.1093/qje/qjz030>: Appendix I.4 (nonlinear impact of shocks and duality with industry structure), Proposition 9 and Corollary 3, equations (86)–(87). Locators are to NBER Working Paper 24007, revised October 2020. Pages 87–88.
