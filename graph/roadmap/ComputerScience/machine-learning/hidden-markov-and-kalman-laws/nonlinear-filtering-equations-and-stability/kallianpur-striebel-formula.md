# Kallianpur-Striebel formula: the nonlinear filter as a Bayes formula on path space

The conditional expectation of a signal functional given observations in additive white noise is a ratio of two integrals over the prior signal law of an exponential likelihood evaluated at the observed path.

**Theorem (Kallianpur–Striebel formula).** Let $X$ be a measurable process with values in a measurable space, with law $\mu_X$ on path space, independent of an $m$-dimensional Brownian motion $W$; let $h$ be measurable with $\mathbb E\int_0^t|h(X_s)|^2ds<\infty$ and $Y_t=\int_0^th(X_s)ds+W_t$. Let $\mu_W$ be Wiener measure on $C([0,t];\mathbb R^m)$. There is a jointly measurable function $(x,y)\mapsto\Lambda_t(x,y)\in(0,\infty)$ on (signal paths) $\times$ (observation paths) such that, for $\mu_X$-almost every $x$, $\Lambda_t(x,\cdot)$ is a version of

$$
\exp\Big(\int_0^th(x_s)^\top dy_s-\frac12\int_0^t|h(x_s)|^2ds\Big)
$$

under $\mu_W$, the stochastic integral being the Wiener integral of the deterministic integrand $h(x_\cdot)$. Then for every bounded measurable $\varphi$, almost surely,

$$
\mathbb E[\varphi(X_t)\mid\mathcal Y_t]=\frac{\int\varphi(x_t)\,\Lambda_t(x,Y)\,\mu_X(dx)}{\int\Lambda_t(x,Y)\,\mu_X(dx)},
$$

and the denominator is positive and finite almost surely.

## Expansion

Under the reference measure making $Y$ a Brownian motion independent of $X$, the law of $(X,Y)$ is $\mu_X\otimes\mu_W$ and the Radon–Nikodym derivative of the original law is $\Lambda_t(X,Y)$; the abstract Bayes formula for conditional expectations under a change of measure, combined with Fubini's theorem on the product space, gives the ratio of integrals over $\mu_X$ with $Y$ held fixed, for almost every observation path. A good expansion adds pages for the abstract Bayes formula, the jointly measurable version of the stochastic integral and the reference measure for the observations.

## Depends on

- [The Kalman filter gives the conditional law given the whole observation history](../../probabilistic-graphical-models/kalman-filter/kalman-filter-is-the-full-history-posterior.md)

## Proof depends on

- [The Kalman filter gives the conditional law given the whole observation history](../../probabilistic-graphical-models/kalman-filter/kalman-filter-is-the-full-history-posterior.md)

## Sources

- G. Kallianpur, C. Striebel, *Estimation of stochastic systems: arbitrary system process with additive white noise observation errors*, The Annals of Mathematical Statistics 39(3):785-801, 1968. Main theorem. <https://doi.org/10.1214/aoms/1177698311>
- A. Bain, D. Crisan, *Fundamentals of Stochastic Filtering*, Stochastic Modelling and Applied Probability 60, Springer, 2009. Chapter 3 (change of measure and the Kallianpur-Striebel formula). <https://doi.org/10.1007/978-0-387-76896-0>
