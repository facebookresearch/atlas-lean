# Input-output covariance with markups

Let a [production network with markups](production-network-with-markups.md) be a nested-CES economy, with every CES aggregator treated as its own producer as in the [standard form](../beyond-hulten-s-theorem/nested-ces-economy-in-standard-form.md). Producer $j$ has elasticity of substitution $\theta_j$. Each row of the cost-based input-output matrix $\tilde\Omega$ of a producer sums to one.

For producers $j, k$ and a factor $f$, the *input-output covariance* is

$$\operatorname{Cov}_{\tilde\Omega^{(j)}}\bigl(\tilde\Psi_{(k)}, \Psi_{(f)}\bigr) = \sum_i \tilde\Omega_{ji}\, \tilde\Psi_{ik}\, \Psi_{if} - \Bigl(\sum_i \tilde\Omega_{ji}\, \tilde\Psi_{ik}\Bigr)\Bigl(\sum_i \tilde\Omega_{ji}\, \Psi_{if}\Bigr).$$

This is the covariance of the $k$th column of $\tilde\Psi$ and the $f$th column of $\Psi$ under the probability vector given by row $j$ of $\tilde\Omega$. It is $0$ when $j$ is a factor, whose row is zero.

## Depends on

- [Production network with markups](production-network-with-markups.md)
- [Nested-CES economy in standard form](../beyond-hulten-s-theorem/nested-ces-economy-in-standard-form.md)

## Proof depends on

None.

## Sources

- D. R. Baqaee and E. Farhi, "Productivity and misallocation in general equilibrium", *The Quarterly Journal of Economics* 135(1):105–163, 2020, <https://doi.org/10.1093/qje/qjz030>: Section 4.1 (model setup), the input-output covariance operator. Locators are to NBER Working Paper 24007, revised October 2020. Pages 26–27.
