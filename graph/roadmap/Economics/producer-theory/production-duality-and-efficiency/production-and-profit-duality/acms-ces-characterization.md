# Arrow-Chenery-Minhas-Solow CES characterization

A two-input constant-returns production function has a constant elasticity of substitution exactly when it is of CES form. The Cobb-Douglas function is the unit-elasticity case and the Leontief function is the zero-elasticity limit.

**Setting.** Let $F(K,L)=Lf(k)$, $k=K/L$, with $f:(0,\infty)\to(0,\infty)$ twice differentiable, $f'>0$ and $f''<0$. The elasticity of substitution is

$$
\sigma(k)=-\frac{f'(k)\,\big(f(k)-kf'(k)\big)}{k\,f(k)\,f''(k)}.
$$

**Theorem (Arrow, Chenery, Minhas and Solow 1961).** $\sigma(k)\equiv\sigma$ is constant on $(0,\infty)$ iff

- for $\sigma\neq 1$, with $\rho=(1-\sigma)/\sigma$, there are $\gamma>0$ and $\delta\in(0,1)$ such that

    $$
    F(K,L)=\gamma\big(\delta K^{-\rho}+(1-\delta)L^{-\rho}\big)^{-1/\rho};
    $$

- for $\sigma=1$, $F(K,L)=\gamma K^\delta L^{1-\delta}$ with $\gamma>0$, $\delta\in(0,1)$.

As $\rho\to 0$ the CES tends to the Cobb-Douglas form, and as $\rho\to\infty$ it tends to $\gamma\min(K,L)$.

## Depends on

- [Allen-Uzawa and Morishima elasticities](../separability-and-activity-analysis/elasticities-of-substitution.md)

## Proof depends on

None.

## Sources

- Arrow, Chenery, Minhas and Solow (1961), Capital-labor substitution and economic efficiency, Review of Economics and Statistics 43(3), 225-250: [doi:10.2307/1927286](https://doi.org/10.2307/1927286)
