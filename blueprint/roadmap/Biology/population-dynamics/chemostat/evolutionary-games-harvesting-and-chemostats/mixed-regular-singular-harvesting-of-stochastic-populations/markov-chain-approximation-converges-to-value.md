# Markov chain approximation converges to value

This page is about a stochastic population under regime switching that is harvested and renewed with bounded rates and with impulses, under a state constraint. It asks whether value functions of discrete controlled Markov chains on a grid approximate the value function of this mixed regular–singular control problem.

Let $\Lambda(t)$ be a continuous-time Markov chain on $\mathcal{M} = \{1,\dots,m_0\}$ (environmental regimes) with generator $\Gamma = (\Gamma_{\alpha\ell})$, independent of a Brownian motion $w$. A harvested population evolves as

$$
X(t) = x + \int_0^t b(X, \Lambda)\, ds + \int_0^t \sigma(X, \Lambda)\, dw - \int_0^t f(X, C)\, ds - Y(t) + Z(t),
$$

where $b(x,\alpha)$ and $\sigma(x,\alpha)$ are the drift and noise coefficients, $C(t)$ is a regular control with values in a compact set $\mathcal{U}$ acting through the harvesting–renewing rate $f(x,c)$ (bounded-rate harvesting if $f > 0$, renewing if $f < 0$), and $Y, Z$ are nondecreasing impulsive controls for instantaneous harvesting and renewing: $Y(t)$ and $Z(t)$ are the amounts harvested and renewed instantaneously up to time $t$. Let $\lambda \ge 0$ be a state-constraint level, $\tau = \inf\{t : X(t) < \lambda\}$, and let $a_1$ be the unit price. Let $a_2, a_3$ be the unit costs of instantaneous harvesting and renewing, with $q = a_1 - a_2$ and $r = a_1 + a_3$. Let $g(x,\alpha,c) \ge 0$ be the running cost of the regular control, $p(x,\alpha,c) = a_1 f(x,c) - g(x,\alpha,c)$ the running price-minus-cost and $\delta > 0$ the discount rate. For a strategy $\Psi = (C,Y,Z)$ write $J(x,\alpha,\Psi)$ for the expectation below, where $\mathbb{E}_{x,\alpha}$ is taken with $X(0^-) = x$ and $\Lambda(0) = \alpha$. The strategy is **admissible**, $\Psi \in \mathcal{A}_{x,\alpha}$, if: $C, Y, Z$ are adapted to $\sigma\{w(s), \Lambda(s) : s \le t\}$, $C$ takes values in $\mathcal{U}$, and $Y, Z$ have nonnegative, nondecreasing, piecewise constant, right-continuous sample paths that never jump together ($\Delta Y(s)\Delta Z(s) = 0$) and do not jump at or after $\tau$ ($\Delta Y(s) = \Delta Z(s) = 0$ for $s \ge \tau$), with jump sizes $\Delta Y(s) = Y(s) - Y(s^-)$ and $\Delta Z(s) = Z(s) - Z(s^-)$; the controlled equation has a unique solution with $X(t) \ge \lambda$ for all $t \in [0,\tau]$; and $0 \le J(x,\alpha,\Psi) < \infty$. The value function, for $x \ge \lambda$ and $\alpha \in \mathcal{M}$, is

$$
V(x,\alpha) = \sup_{\Psi \in \mathcal{A}_{x,\alpha}} J(x,\alpha,\Psi), \qquad J(x,\alpha,\Psi) = \mathbb{E}_{x,\alpha}\Big[ \int_0^\tau e^{-\delta s} p(X, \Lambda, C)\, ds + \int_0^\tau e^{-\delta s} q\, dY - \int_0^\tau e^{-\delta s} r\, dZ \Big].
$$

Fix a large level $U > \lambda$ and a step $h > 0$ with $U$ a multiple of $h$, and let $S_h = \{kh : k = 0, 1, 2, \dots,\ \lambda - h \le kh \le U\}$. A controlled Markov chain $(X^h_n, \Lambda^h_n)$ on $S_h \times \mathcal{M}$ is driven at step $n$ by a step type $\pi^h_n \in \{0, 1, -1\}$ (diffusion, impulsive harvesting, impulsive renewing) and a regular control $C^h_n \in \mathcal{U}$, both chosen from the chain's past and present only. At a diffusion step from $(x,\alpha)$ with control $c$, let $Q_h = \sigma^2(x,\alpha) + h|b(x,\alpha) - f(x,c)| - h^2\Gamma_{\alpha\alpha} + h$. The chain then moves to $(x+h,\alpha)$ with probability $(\sigma^2(x,\alpha)/2 + (b(x,\alpha) - f(x,c))^+ h)/Q_h$, to $(x-h,\alpha)$ with probability $(\sigma^2(x,\alpha)/2 + (b(x,\alpha) - f(x,c))^- h)/Q_h$, to $(x,\ell)$ for $\ell \ne \alpha$ with probability $h^2\Gamma_{\alpha\ell}/Q_h$, and stays with probability $h/Q_h$, over the time step $\Delta t^h = h^2/Q_h$; here $u^+ = \max\{u,0\}$ and $u^- = \max\{-u,0\}$. A harvesting step moves $x$ to $x - h$ with $\Delta Y^h_n = h$, and a renewing step moves $x$ to $x + h$ with $\Delta Z^h_n = h$, both with $\Delta t^h = 0$; otherwise $\Delta Y^h_n = \Delta Z^h_n = 0$. With $\Delta t^h_k$ the time step taken at step $k$, $t^h_n = \sum_{k<n}\Delta t^h_k$ and $\eta_h = \inf\{n : X^h_n < \lambda\}$, the value function of the chain started at $(X^h_0, \Lambda^h_0) = (x,\alpha)$ is

$$
V^h(x,\alpha) = \sup_{(\pi^h, C^h)} \mathbb{E}\sum_{k=0}^{\eta_h - 1} e^{-\delta t^h_k}\big\{p(X^h_k, \Lambda^h_k, C^h_k)\,\Delta t^h_k + q\,\Delta Y^h_k - r\,\Delta Z^h_k\big\},
$$

the supremum running over all such sequences of step types and regular controls. The convergence below holds at each $(x,\alpha)$.

**Theorem.** Assume: (a) the coefficients $b$ and $\sigma$ are locally Lipschitz in $x$ and the controlled equation has unique nonnegative solutions; (b) $\mathcal{U}$ is compact with $0 \in \mathcal{U}$, $a_1 > a_2 > 0$, $a_3 > 0$, and $f$, $g$ are continuous and bounded with $f(\cdot, 0) = 0$. Then Markov chain approximation value functions $V^h$ converge to $V$ as $h \to 0$.

## Sources

- Ky Q. Tran, Bich T. N. Le, George Yin, "Harvesting of a Stochastic Population Under a Mixed Regular-Singular Control Formulation", Journal of Optimization Theory and Applications 195 (2022), 1106–1132, <https://doi.org/10.1007/s10957-022-02127-7>. Published version of arXiv:2110.14418, cited next; locators there refer to the arXiv version.
- K. Q. Tran, L. T. N. Bich, George Yin, "Harvesting of a stochastic population under a mixed regular-singular control formulation", arXiv (2021). Theorem 4.1. <https://doi.org/10.48550/arXiv.2110.14418>
