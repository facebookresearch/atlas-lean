# Crisanti–Sommers variational functional for mixed spherical spin glasses

For mixed spherical $p$-spin glasses with covariance $\xi(t)$ and external field $h$, the Crisanti–Sommers functional expresses the Parisi variational bound in closed integral form directly in terms of the cumulative overlap distribution $\mu$ on $[0, 1]$.

Let $\xi(t) = \sum_{p = 2}^{\infty} \beta_p^2 t^p$ be a spherical spin-glass mixture polynomial with $\beta_p \ge 0$, $\xi(1) > 0$, and radius of convergence strictly greater than $1$, and let $h \in \mathbb{R}$ be an external magnetic field. Let $\mathcal{M}([0, 1])$ denote the set of probability measures $\mu$ on $[0, 1]$ with right-continuous cumulative distribution function $m(s) := \mu([0, s])$ satisfying $m(1) = 1$, and define the tail integral

$$
\hat{m}(q) := \int_{q}^{1} m(s)\, ds, \qquad q \in [0, 1].
$$

Restrict to the admissible class $\mathcal{M}_0([0, 1]) := \{\mu \in \mathcal{M}([0, 1]) : \mu(\{1\}) = 0 \text{ and } \hat{m}(q) > 0 \text{ for all } q \in [0, 1)\}$ (in particular, every measure with $q_* := \sup \operatorname{supp}(\mu) < 1$ satisfies $m(s) = 1$ and $\hat{m}(q) = 1 - q$ on $[q_*, 1]$).

**Definition (Crisanti–Sommers, 1992; Talagrand, 2006, Proposition 1.1; Chen, 2013, §1).** For every admissible overlap measure $\mu \in \mathcal{M}_0([0, 1])$, the *Crisanti–Sommers spherical Parisi functional* is

$$
\mathcal{P}_{\mathrm{CS}}(\mu) := \frac{1}{2}\biggl(h^2\, \hat{m}(0) + \int_{0}^{1} \xi'(q)\, m(q)\, dq + \int_{0}^{1} \Bigl(\frac{1}{\hat{m}(q)} - \frac{1}{1 - q}\Bigr)\, dq\biggr) \in (-\infty, +\infty].
$$

When $q_* = \sup \operatorname{supp}(\mu) < 1$, the integrand $\hat{m}(q)^{-1} - (1 - q)^{-1}$ vanishes identically on $[q_*, 1]$, and $\int_0^{q_*} (1 - q)^{-1}\, dq = -\log(1 - q_*)$, yielding the equivalent finite-support form

$$
\mathcal{P}_{\mathrm{CS}}(\mu) = \frac{1}{2}\biggl(h^2\, \hat{m}(0) + \int_{0}^{1} \xi'(q)\, m(q)\, dq + \int_{0}^{q_*} \frac{dq}{\hat{m}(q)} + \log\bigl(1 - q_*\bigr)\biggr).
$$

Equivalently, integrating by parts using $\xi'(0) = 0$ rewrites $\int_0^1 \xi'(q)\, m(q)\, dq = \int_0^1 \xi''(q)\, \hat{m}(q)\, dq$. Unlike the discrete Ising Parisi functional (which requires solving a nonlinear backward PDE), the Gaussian integral over the spherical constraint reduces the spherical Parisi functional to an explicit one-dimensional functional of $m$ and the reciprocal-tail entropy $\frac{1}{2}\int_0^1 (\hat{m}(q)^{-1} - (1 - q)^{-1})\, dq$.

## Depends on

- [The Parisi functional](../sherrington-kirkpatrick-model/parisi-functional.md): discrete Ising Parisi functional contrasted with the explicit spherical integral form
- [Ruelle probability cascades](ruelle-probability-cascades.md): step-function cumulative overlap distributions arising from Ruelle probability cascades
- [Monotone trial CDFs and reciprocal-tail entropy](../random-perceptrons/reciprocal-trial-entropy.md): reciprocal-tail entropy integral $\frac{1}{2}\int_0^1 (\hat{m}(q)^{-1} - (1-q)^{-1})\,dq$

## Proof depends on

None.

## Background

- [The spherical perceptron variational pressure](../random-perceptrons/spherical-variational-pressure.md): spherical variational pressure using the same reciprocal-tail entropy functional

## Sources

- M. Talagrand, "Free energy of the spherical mean field model", *Probability Theory and Related Fields* 134 (2006), 339–382, Proposition 1.1 and §2, [doi:10.1007/s00440-005-0433-8](https://doi.org/10.1007/s00440-005-0433-8).
- W.-K. Chen, "The Aizenman–Sims–Starr scheme and Parisi formula for mixed $p$-spin spherical models", *Electronic Journal of Probability* 18 (2013), no. 94, 1–14, §1, [doi:10.1214/EJP.v18-2580](https://doi.org/10.1214/EJP.v18-2580).
