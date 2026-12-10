# Verification lemma for harvesting-renewing value

This page is about a stochastic population under regime switching that is harvested and renewed with bounded rates and with impulses, under a state constraint. It asks which functions give upper bounds for the value function of this mixed regular–singular control problem.

Let $\Lambda(t)$ be a continuous-time Markov chain on $\mathcal{M} = \{1,\dots,m_0\}$ (environmental regimes) with generator $\Gamma = (\Gamma_{\alpha\ell})$, independent of a Brownian motion $w$. A harvested population evolves as

$$
X(t) = x + \int_0^t b(X, \Lambda)\, ds + \int_0^t \sigma(X, \Lambda)\, dw - \int_0^t f(X, C)\, ds - Y(t) + Z(t),
$$

where $b(x,\alpha)$ and $\sigma(x,\alpha)$ are the drift and noise coefficients, $C(t)$ is a regular control with values in a compact set $\mathcal{U}$ acting through the harvesting–renewing rate $f(x,c)$ (bounded-rate harvesting if $f > 0$, renewing if $f < 0$), and $Y, Z$ are nondecreasing impulsive controls for instantaneous harvesting and renewing: $Y(t)$ and $Z(t)$ are the amounts harvested and renewed instantaneously up to time $t$. Let $\lambda \ge 0$ be a state-constraint level, $\tau = \inf\{t : X(t) < \lambda\}$, and let $a_1$ be the unit price. Let $a_2, a_3$ be the unit costs of instantaneous harvesting and renewing, with $q = a_1 - a_2$ and $r = a_1 + a_3$. Let $g(x,\alpha,c) \ge 0$ be the running cost of the regular control, $p(x,\alpha,c) = a_1 f(x,c) - g(x,\alpha,c)$ the running price-minus-cost and $\delta > 0$ the discount rate. For a strategy $\Psi = (C,Y,Z)$ write $J(x,\alpha,\Psi)$ for the expectation below, where $\mathbb{E}_{x,\alpha}$ is taken with $X(0^-) = x$ and $\Lambda(0) = \alpha$. The strategy is **admissible**, $\Psi \in \mathcal{A}_{x,\alpha}$, if: $C, Y, Z$ are adapted to $\sigma\{w(s), \Lambda(s) : s \le t\}$, $C$ takes values in $\mathcal{U}$, and $Y, Z$ have nonnegative, nondecreasing, piecewise constant, right-continuous sample paths that never jump together ($\Delta Y(s)\Delta Z(s) = 0$) and do not jump at or after $\tau$ ($\Delta Y(s) = \Delta Z(s) = 0$ for $s \ge \tau$), with jump sizes $\Delta Y(s) = Y(s) - Y(s^-)$ and $\Delta Z(s) = Z(s) - Z(s^-)$; the controlled equation has a unique solution with $X(t) \ge \lambda$ for all $t \in [0,\tau]$; and $0 \le J(x,\alpha,\Psi) < \infty$. The value function, for $x \ge \lambda$ and $\alpha \in \mathcal{M}$, is

$$
V(x,\alpha) = \sup_{\Psi \in \mathcal{A}_{x,\alpha}} J(x,\alpha,\Psi), \qquad J(x,\alpha,\Psi) = \mathbb{E}_{x,\alpha}\Big[ \int_0^\tau e^{-\delta s} p(X, \Lambda, C)\, ds + \int_0^\tau e^{-\delta s} q\, dY - \int_0^\tau e^{-\delta s} r\, dZ \Big].
$$

For a function $\Phi$ on $[\lambda,\infty) \times \mathcal{M}$ with $\Phi(\cdot,\alpha) \in C^2$, $\Phi'$ and $\Phi''$ are its first and second derivatives in $x$, and the generator of $(X,\Lambda)$ without control is

$$
\mathcal{L}\Phi(x,\alpha) = b(x,\alpha)\Phi'(x,\alpha) + \tfrac12 \sigma^2(x,\alpha)\Phi''(x,\alpha) + \sum_{\ell \in \mathcal{M}} \Gamma_{\alpha\ell}\Phi(x,\ell).
$$

In $\mathcal{G}\Phi(x,\alpha)$ the maximum runs over $c \in \mathcal{U}$, with $p = p(x,\alpha,c)$ and $f = f(x,c)$. The inequalities are required, and the bound $\Phi \ge V$ holds, at every $(x,\alpha)$ with $x \ge \lambda$.

**Lemma.** Assume: (a) the coefficients $b$ and $\sigma$ are locally Lipschitz in $x$ and the controlled equation has unique nonnegative solutions; (b) $\mathcal{U}$ is compact with $0 \in \mathcal{U}$, $a_1 > a_2 > 0$, $a_3 > 0$, and $f$, $g$ are continuous and bounded with $f(\cdot, 0) = 0$. A nonnegative $\Phi(\cdot,\alpha) \in C^2$ solving the coupled quasi-variational inequalities $\max\{\mathcal{G}\Phi, q - \Phi', \Phi' - r\} \le 0$, with $\mathcal{G}\Phi = (\mathcal{L} - \delta)\Phi + \max_{c}[p - \Phi' f]$ and $\mathcal{L}$ the generator of $(X,\Lambda)$, dominates $V$.

## Expansion

The lemma is Itô–Dynkin's formula for regime-switching diffusions with jumps from $Y$ and $Z$.

## Sources

- Ky Q. Tran, Bich T. N. Le, George Yin, "Harvesting of a Stochastic Population Under a Mixed Regular-Singular Control Formulation", Journal of Optimization Theory and Applications 195 (2022), 1106–1132, <https://doi.org/10.1007/s10957-022-02127-7>. Published version of arXiv:2110.14418, cited next; locators there refer to the arXiv version.
- K. Q. Tran, L. T. N. Bich, George Yin, "Harvesting of a stochastic population under a mixed regular-singular control formulation", arXiv (2021). Lemma 3.1. <https://doi.org/10.48550/arXiv.2110.14418>
