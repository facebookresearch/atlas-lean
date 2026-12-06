# Mild solutions of the multiplicative SHE with measure initial data and the chaos series from a point

For nonnegative measure initial data with Gaussian-dominated tails, the multiplicative 1D stochastic heat equation has a unique random field solution; started from a point mass, its solution is given by an explicit Wiener chaos series.

1. Let $\mu$ be a nonnegative Borel measure on $\mathbb{R}$ with $\int_{\mathbb{R}} e^{-a x^2}\, \mu(dx) < \infty$ for all $a > 0$. Then the stochastic integral equation of $\partial_t u = \frac{\nu}{2} \partial_x^2 u + \lambda u\, \dot W$ with initial data $\mu$ has a random field solution $u = \{u(t, x) : t > 0,\ x \in \mathbb{R}\}$, which is unique in the sense of versions, and $(t, x) \mapsto u(t, x)$ is $L^p(\Omega)$-continuous for all integers $p \ge 2$.
2. The solution of $\partial_t Z = \frac{1}{2} \partial_{xx} Z + \beta W Z$ with $Z(s, \cdot) = \delta_0(\cdot - y)$ has the chaos representation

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

- L. Chen and R. C. Dalang, *Moments and growth indices for the nonlinear stochastic heat equation with rough initial conditions*, Ann. Probab. 43 (2015), 3006–3051, arXiv:1307.0600, condition (1.9) and Theorem 2.4 (with $\rho(u) = \lambda u$), [Project Euclid](https://doi.org/10.1214/14-AOP954).
- T. Alberts, K. Khanin, and J. Quastel, *The intermediate disorder regime for directed polymers in dimension 1+1*, Ann. Probab. 42 (2014), 1212–1256, arXiv:1202.4398, Theorem 2.2 (the chaos representation of $\mathcal{Z}_\beta(s, y; t, x)$) and the remark after it, [Project Euclid](https://doi.org/10.1214/13-AOP858).
