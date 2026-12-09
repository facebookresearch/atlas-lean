# Wiener chaos series of the multiplicative SHE started from a point

The solution of the multiplicative 1D stochastic heat equation started from a point mass is an explicit Wiener chaos series of iterated space-time white-noise integrals against heat kernels.

The solution of $\partial_t Z = \frac{1}{2} \partial_{xx} Z + \beta W Z$ with $Z(s, \cdot) = \delta_0(\cdot - y)$ has the chaos representation

$$
Z(s, y; t, x) = \varrho(t - s, x - y) + \sum_{k=1}^{\infty} \beta^k \int_{\Delta_k(s, t]} \int_{\mathbb{R}^k} \prod_{i=1}^{k} W(t_i, x_i)\, \varrho(t_i - t_{i-1}, x_i - x_{i-1})\, \varrho(t - t_k, x - x_k)\, dx_i\, dt_i,
$$

where $\varrho$ is the heat kernel, $\Delta_k(s, t] = \{s = t_0 < t_1 < \dots < t_k < t\}$ and $x_0 = y$.

## Depends on

- [Existence and uniqueness of Walsh mild solutions to the 1D stochastic heat equation](stochastic-heat-equation-walsh-mild-solution.md)
- [The Walsh stochastic integral against space-time white noise](walsh-stochastic-integral.md)

## Proof depends on

- [Existence and uniqueness of Walsh mild solutions to the 1D stochastic heat equation](stochastic-heat-equation-walsh-mild-solution.md)
- [The Walsh stochastic integral against space-time white noise](walsh-stochastic-integral.md)

## Sources

- T. Alberts, K. Khanin, and J. Quastel, *The intermediate disorder regime for directed polymers in dimension 1+1*, Ann. Probab. 42 (2014), 1212–1256, arXiv:1202.4398, Theorem 2.7 (third item, the chaos representation of $\mathcal{Z}_\beta(s, y; t, x)$) and the second remark after it (its identification as the chaos solution of the stochastic heat equation), [Project Euclid](https://doi.org/10.1214/13-AOP858).
