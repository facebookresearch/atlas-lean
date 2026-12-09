# Markup shocks in Cobb–Douglas economies

**Theorem.** In a nested-CES [production network with markups](../productivity-and-misallocation/production-network-with-markups.md) with one factor $L$ and $\theta_j = 1$ for every producer $j$, under the hypotheses of [factor shares after productivity and markup shocks](../productivity-and-misallocation/factor-shares-after-productivity-and-markup-shocks.md), for every producer $k$,

$$\frac{\partial \log Y}{\partial \log \mu_k} = -\tilde\lambda_k + \lambda_k\,\frac{\Psi_{kL}}{\Lambda_L} = -\tilde\lambda_k\Bigl(1 - \frac{\lambda_k}{\tilde\lambda_k}\,\frac{\Psi_{kL}}{\Lambda_L}\Bigr).$$

**Proof.**

- *Factor share.* With $\theta_j = 1$, every covariance term of the markup system in factor shares after productivity and markup shocks vanishes, leaving

    $$\partial\log\Lambda_L/\partial\log\mu_k = -\lambda_k\Psi_{kL}/\Lambda_L.$$

- *Cost-based weight of the factor.* With one factor, each good's row of $\tilde\Omega$ sums to one, so $\tilde\Omega_{GL} = \mathbf 1 - \tilde\Omega_{GG}\mathbf 1$. By the blocks of $\tilde\Psi$ in the [first-order price system with markups](first-order-price-system-with-markups.md),

    $$\tilde\Psi_{GL} = \tilde\Psi_{GG}(I - \tilde\Omega_{GG})\mathbf 1 = \mathbf 1.$$

    Hence $\tilde\Lambda_L = b^{\top}\tilde\Psi_{GL} = \sum_i b_i = 1$.

- *Output.* The second formula of [aggregation with markups](../productivity-and-misallocation/aggregation-with-markups.md) gives

    $$\partial\log Y/\partial\log\mu_k = -\tilde\lambda_k - 1 \cdot (-\lambda_k\Psi_{kL}/\Lambda_L).$$

    The second form follows when $\tilde\lambda_k \ne 0$. ∎

## Depends on

- [Production network with markups](../productivity-and-misallocation/production-network-with-markups.md)

## Proof depends on

- [Factor shares after productivity and markup shocks](../productivity-and-misallocation/factor-shares-after-productivity-and-markup-shocks.md)
- [First-order price system with markups](first-order-price-system-with-markups.md)
- [Aggregation with markups](../productivity-and-misallocation/aggregation-with-markups.md)

## Sources

- D. R. Baqaee and E. Farhi, "Productivity and misallocation in general equilibrium", *The Quarterly Journal of Economics* 135(1):105–163, 2020, <https://doi.org/10.1093/qje/qjz030>: Appendix K, Example K.3. Locators are to NBER Working Paper 24007, revised October 2020. Page 94.
