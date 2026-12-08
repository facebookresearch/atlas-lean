# Misallocation results beyond CES

In a [production network with markups](../productivity-and-misallocation/production-network-with-markups.md) with general twice differentiable constant-returns cost functions, producer $j$ has Allen–Uzawa elasticities

$$\theta_j(x, y) = C_j\,\partial_x\partial_y C_j/(\partial_x C_j\,\partial_y C_j).$$

Define its *input-output substitution operator* on vectors $u, v$ by

$$\Phi_j(u, v) = -\sum_{x, y} \Omega_{jx}\bigl[\delta_{xy} + \Omega_{jy}(\theta_j(x, y) - 1)\bigr]\, u_x\, v_y,$$

the sum running over all inputs, own elasticities included.

Here $\Omega_{jx}$ is $j$'s expenditure share in cost of input $x$, the cost-based share $\tilde\Omega_{jx}$, and $\Omega^{(j)}$ is that row.

**Theorem.**

1. $\Phi_j$ satisfies

    $$\Phi_j(u, v) = \frac12 E_{\Omega^{(j)}}\bigl((\theta_j(x, y) - 1)(u_x - u_y)(v_x - v_y)\bigr),$$

    where $x, y$ are drawn independently from $j$'s row of $\Omega$.

2. If $j$ has a CES technology with elasticity $\theta_j$, then $\Phi_j(u, v) = (\theta_j - 1)\operatorname{Cov}_{\Omega^{(j)}}(u, v)$.
3. The results of [factor shares after productivity and markup shocks](../productivity-and-misallocation/factor-shares-after-productivity-and-markup-shocks.md) and of the [distance to the efficient frontier](../productivity-and-misallocation/distance-to-the-efficient-frontier.md) hold for general cost functions, with each term

    $$(\theta_j - 1)\operatorname{Cov}_{\Omega^{(j)}}(\tilde\Psi_{(k)}, \Psi_{(f)})$$

    replaced by $\Phi_j(\tilde\Psi_{(k)}, \Psi_{(f)})$.

## Depends on

- [Distance to the efficient frontier](../productivity-and-misallocation/distance-to-the-efficient-frontier.md)
- [Factor shares after productivity and markup shocks](../productivity-and-misallocation/factor-shares-after-productivity-and-markup-shocks.md)

## Proof depends on

- [Factor shares after productivity and markup shocks](../productivity-and-misallocation/factor-shares-after-productivity-and-markup-shocks.md)

## Proof sketch

A proof must:

- for part 1, use the symmetry $\theta_j(x, y) = \theta_j(y, x)$ and the homogeneity identity $\sum_y \Omega_{jy}\,\theta_j(x, y) = 0$, from the homogeneity of degree zero of $\partial_x C_j$;
- for part 2, use the CES values $\theta_j(x, y) = \theta_j$ for $x \ne y$ and $\theta_j(x, x) = -\theta_j(1 - \Omega_{jx})/\Omega_{jx}$;
- for part 3, redo the log-linearization with the share elasticities $\delta_{xy} + \Omega_{jy}(\theta_j(x, y) - 1)$ in place of the CES ones.

This is the markup counterpart of [second-order impact beyond CES](../beyond-hulten-s-theorem/second-order-impact-beyond-ces.md).

## Sources

- D. R. Baqaee and E. Farhi, "Productivity and misallocation in general equilibrium", *The Quarterly Journal of Economics* 135(1):105–163, 2020, <https://doi.org/10.1093/qje/qjz030>: Appendix I.1 (beyond CES), equations (82)–(83). Locators are to NBER Working Paper 24007, revised October 2020. Pages 84–85.
