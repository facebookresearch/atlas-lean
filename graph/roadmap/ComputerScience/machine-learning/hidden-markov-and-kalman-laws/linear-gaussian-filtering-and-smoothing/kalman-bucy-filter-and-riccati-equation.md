# Kalman-Bucy filter and its Riccati differential equation

For a linear stochastic system with Gaussian initial state observed in white noise, the conditional law of the state is Gaussian, its mean solves a linear filter driven by the innovations, and its covariance solves a deterministic Riccati differential equation.

**Theorem (Kalman–Bucy filter).** On a filtered probability space let $W$ and $V$ be independent standard Brownian motions in $\mathbb R^{q}$ and $\mathbb R^{r}$, let $A,B,C,D$ be continuous matrix functions on $[0,T]$ with $D(t)D(t)^\top$ positive definite for all $t$, and let $X_0\sim N(m_0,P_0)$ be independent of $(W,V)$. Consider

$$
dX_t=A(t)X_t\,dt+B(t)\,dW_t,\qquad dY_t=C(t)X_t\,dt+D(t)\,dV_t,\qquad Y_0=0 .
$$

Let $\mathcal Y_t=\sigma(Y_s:s\le t)$ and $R(t)=D(t)D(t)^\top$. Then the conditional law of $X_t$ given $\mathcal Y_t$ is $N(m_t,P_t)$, where $P$ is the unique symmetric positive semidefinite solution of the Riccati equation

$$
\dot P_t=A P_t+P_tA^\top+BB^\top-P_tC^\top R^{-1}CP_t,\qquad P(0)=P_0,
$$

and $m$ solves $dm_t=A m_t\,dt+P_tC^\top R^{-1}(dY_t-Cm_t\,dt)$ with $m(0)=m_0$. In particular $P_t$ does not depend on the observations.

## Expansion

The pair $(X,Y)$ is jointly Gaussian, so the conditional mean is the orthogonal projection onto the closed affine span of the observations, that is, the closed linear span of the constants and the observations. Writing that projection through the innovations, whitened to $R(t)^{-1/2}(dY_t-Cm_t\,dt)$, the increments of a standard Brownian motion, gives the filter equation, and Itô's formula for the error covariance gives the Riccati equation. A good expansion adds pages for the Gaussian conditioning of jointly Gaussian processes, the continuous-time innovation process, and existence and uniqueness for the matrix Riccati differential equation.

## Depends on

- [The Kalman filter gives the conditional law given the whole observation history](../../probabilistic-graphical-models/kalman-filter/kalman-filter-is-the-full-history-posterior.md)
- [Kalman gain](../../probabilistic-graphical-models/kalman-filter/gain.md)

## Proof depends on

- [The Kalman filter gives the conditional law given the whole observation history](../../probabilistic-graphical-models/kalman-filter/kalman-filter-is-the-full-history-posterior.md)
- [Kalman gain](../../probabilistic-graphical-models/kalman-filter/gain.md)
- [The posterior covariance is positive semidefinite](../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/gaussian-conditioning/pos-semidef-sub-mul-inv-mul.md)

## Sources

- R. E. Kalman, R. S. Bucy, *New results in linear filtering and prediction theory*, Journal of Basic Engineering 83(1):95-108, 1961. Sections 5-7 (the continuous-time filter and variance equation). <https://doi.org/10.1115/1.3658902>
- A. Bain, D. Crisan, *Fundamentals of Stochastic Filtering*, Stochastic Modelling and Applied Probability 60, Springer, 2009. Chapter 6 (finite-dimensional filters; the Kalman-Bucy filter). <https://doi.org/10.1007/978-0-387-76896-0>
