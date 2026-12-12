# Liptser-Shiryaev: conditionally Gaussian filtering equations

When a partially observed process is linear in its unobserved component given the observed path, and the initial law of this component is conditionally Gaussian, the conditional law of the unobserved component is Gaussian and its mean and covariance solve closed filtering equations driven by the observations.

**Theorem (Liptser–Shiryaev conditionally Gaussian filter).** On $[0,T]$ let $(\theta_t,\xi_t)$ with $\theta_t\in\mathbb R^k$ unobserved and $\xi_t\in\mathbb R^l$ observed satisfy

$$
d\theta_t=\big(a_0(t,\xi)+a_1(t,\xi)\theta_t\big)dt+b_1(t,\xi)\,dW_1(t)+b_2(t,\xi)\,dW_2(t),
$$

$$
d\xi_t=\big(A_0(t,\xi)+A_1(t,\xi)\theta_t\big)dt+B_1(t,\xi)\,dW_1(t)+B_2(t,\xi)\,dW_2(t),
$$

where $W_1,W_2$ are independent Brownian motions, independent of $(\theta_0,\xi_0)$. Assume the following sufficient regime: every coefficient $c(t,\xi)$ is a progressively measurable (nonanticipating) functional of the observed path, uniformly bounded, and Lipschitz in the path for the supremum norm on $[0,t]$, so that the system has a unique strong solution; the ellipticity condition $B\circ B(t,\xi)=B_1B_1^\top+B_2B_2^\top\ge\varepsilon I$ holds for some $\varepsilon>0$; $\mathbb E|\theta_0|^2<\infty$; and the conditional law of $\theta_0$ given $\xi_0$ is Gaussian $N(m_0,\gamma_0)$ with $m_0,\gamma_0$ measurable functions of $\xi_0$. Then for every $t$ the conditional law of $\theta_t$ given $\mathcal F^\xi_t$ is Gaussian $N(m_t,\gamma_t)$, where, writing $b\circ B=b_1B_1^\top+b_2B_2^\top$ and $b\circ b=b_1b_1^\top+b_2b_2^\top$,

$$
dm_t=(a_0+a_1m_t)\,dt+\big(b\circ B+\gamma_tA_1^\top\big)(B\circ B)^{-1}\big(d\xi_t-(A_0+A_1m_t)\,dt\big),
$$

$$
\dot\gamma_t=a_1\gamma_t+\gamma_ta_1^\top+b\circ b-\big(b\circ B+\gamma_tA_1^\top\big)(B\circ B)^{-1}\big(b\circ B+\gamma_tA_1^\top\big)^\top,
$$

with coefficients evaluated at $(t,\xi)$. The equation for $\gamma$ is a Riccati equation whose coefficients depend on the observed path; when they do not, the filter is the Kalman–Bucy filter with correlated noises.

## Expansion

Conditionally on the observed path, the pair is a linear Gaussian system, so the conditional characteristic function of $\theta_t$ is Gaussian; this is proved by applying the general filtering equations to exponentials $\exp(i\langle u,\theta_t\rangle)$ and showing that the Gaussian ansatz with the displayed moments solves them, uniqueness of the filtering equations completing the argument. A good expansion adds pages for the general filtering equations of Liptser and Shiryaev, the Gaussian ansatz, and the matrix Riccati equation with random coefficients.

## Depends on

- [The Kalman filter gives the conditional law given the whole observation history](../../probabilistic-graphical-models/kalman-filter/kalman-filter-is-the-full-history-posterior.md)

## Proof depends on

- [The Kalman filter gives the conditional law given the whole observation history](../../probabilistic-graphical-models/kalman-filter/kalman-filter-is-the-full-history-posterior.md)
- [Kalman-Bucy filter and its Riccati differential equation](../linear-gaussian-filtering-and-smoothing/kalman-bucy-filter-and-riccati-equation.md)
- [Fujisaki-Kallianpur-Kunita: the innovation process of nonlinear filtering is a Brownian motion](innovation-process-of-nonlinear-filtering-is-brownian.md)

## Sources

- R. S. Liptser, A. N. Shiryaev, *Statistics of Random Processes II: Applications (2nd ed.)*, Stochastic Modelling and Applied Probability 6, Springer, 2001. Chapter 11 (conditionally Gaussian processes) and Chapter 12 (filtering equations for conditionally Gaussian processes). <https://doi.org/10.1007/978-3-662-10028-8>
