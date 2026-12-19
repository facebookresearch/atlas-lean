# Clark's robust filter: the conditional law depends continuously on the observation path

For diffusions observed in white noise with a bounded smooth observation function, the filter has a version that depends locally Lipschitz continuously on the observation path in the uniform topology.

**Theorem (robust filter).** Let $X$ be a diffusion on $\mathbb R^d$ with bounded smooth coefficients and uniformly elliptic diffusion matrix, independent of an $m$-dimensional Brownian motion $W$, let $h\in C_b^2(\mathbb R^d;\mathbb R^m)$, and let $Y_t=\int_0^th(X_s)ds+W_t$. There is a map $\Phi_t:C([0,t];\mathbb R^m)\to\mathcal P(\mathbb R^d)$ such that (i) $\pi_t=\Phi_t(Y_{[0,t]})$ almost surely, where $\pi_t$ is the conditional law of $X_t$ given $\mathcal Y_t$; and (ii) for every bounded Lipschitz $\varphi$ and every $R>0$ there is $K$ with

$$
|\Phi_t(y)(\varphi)-\Phi_t(y')(\varphi)|\le K\,\sup_{s\le t}|y_s-y'_s|\qquad\text{for }\sup_{s\le t}|y_s|,\ \sup_{s\le t}|y'_s|\le R .
$$

## Expansion

Integrating by parts, $\int_0^th(X_s)^\top dY_s=h(X_t)^\top Y_t-\int_0^tY_s^\top dh(X_s)$, which removes the stochastic integral in $Y$ from the Kallianpur–Striebel weight; the resulting expression is a continuous functional of the path $y$, and the gauge-transformed Zakai equation becomes a parabolic equation with path-dependent coefficients. A good expansion adds pages for the integration-by-parts identity, the gauge transformation and continuity estimates for the robust equation.

## Depends on

- [The Kalman filter gives the conditional law given the whole observation history](../../probabilistic-graphical-models/kalman-filter/kalman-filter-is-the-full-history-posterior.md)

## Proof depends on

- [The Kalman filter gives the conditional law given the whole observation history](../../probabilistic-graphical-models/kalman-filter/kalman-filter-is-the-full-history-posterior.md)
- [Kallianpur-Striebel formula: the nonlinear filter as a Bayes formula on path space](kallianpur-striebel-formula.md)
- [Zakai equation for the unnormalized conditional distribution](zakai-equation-for-the-unnormalized-filter.md)

## Sources

- J. M. C. Clark, *The design of robust approximations to the stochastic differential equations of nonlinear filtering*, Communication Systems and Random Process Theory (NATO Advanced Study Institute), Sijthoff and Noordhoff, pp. 721-734, 1978. Main construction. <https://doi.org/10.1007/978-94-011-7577-7_41>
- M. H. A. Davis, *On a multiplicative functional transformation arising in nonlinear filtering theory*, Zeitschrift fur Wahrscheinlichkeitstheorie und Verwandte Gebiete 54(2):125-139, 1980. Main theorems. <https://doi.org/10.1007/BF00531444>
