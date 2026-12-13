# Factor shares after productivity and markup shocks

In a nested-CES [production network with markups](production-network-with-markups.md), with the [input-output covariance with markups](input-output-covariance-with-markups.md), suppose the equilibrium is differentiable in $(\log A, \log \mu)$.

**Theorem.** The responses of the factor income shares solve the linear systems

$$\frac{\partial \log \Lambda_f}{\partial \log A_k} = \sum_j \frac{\lambda_j}{\mu_j}(\theta_j - 1)\operatorname{Cov}_{\tilde\Omega^{(j)}}\Bigl(\tilde\Psi_{(k)} - \sum_g \tilde\Psi_{(g)}\,\frac{\partial \log \Lambda_g}{\partial \log A_k},\ \frac{\Psi_{(f)}}{\Lambda_f}\Bigr)$$

and

$$\frac{\partial \log \Lambda_f}{\partial \log \mu_k} = -\sum_j \frac{\lambda_j}{\mu_j}(\theta_j - 1)\operatorname{Cov}_{\tilde\Omega^{(j)}}\Bigl(\tilde\Psi_{(k)} + \sum_g \tilde\Psi_{(g)}\,\frac{\partial \log \Lambda_g}{\partial \log \mu_k},\ \frac{\Psi_{(f)}}{\Lambda_f}\Bigr) - \lambda_k\,\frac{\Psi_{kf}}{\Lambda_f}.$$

Together with [aggregation with markups](aggregation-with-markups.md), these determine $\partial \log Y/\partial \log A_k$ and $\partial \log Y/\partial \log \mu_k$.

## Depends on

- [Input-output covariance with markups](input-output-covariance-with-markups.md)

## Proof depends on

- [Aggregation with markups](aggregation-with-markups.md)

## Proof sketch

A proof must:

- log-linearize the price system,

    $$d\log p = \tilde\Psi(d\log\mu - d\log A) + \sum_g \tilde\Psi_{(g)}\, d\log w_g;$$

- derive the CES expenditure-share responses,

    $$d\Omega_{ji} = (1 - \theta_j)\,\Omega_{ji}\,(d\log p_i - \sum_l \tilde\Omega_{jl}\, d\log p_l),$$

    adjusted for the markup of $j$;

- propagate them to the sales shares through $\lambda^{\top} = b^{\top}\Psi$ and to factor income;
- for markup shocks, account for the direct effect of $\mu_k$ on $k$'s revenue-based input shares, which gives the last term;
- state when each system has a unique solution.

## Sources

- D. R. Baqaee and E. Farhi, "Productivity and misallocation in general equilibrium", *The Quarterly Journal of Economics* 135(1):105–163, 2020, <https://doi.org/10.1093/qje/qjz030>: Section 4.2, Propositions 2 and 3 and equations (9) and (12). Locators are to NBER Working Paper 24007, revised October 2020. Pages 27–30.
