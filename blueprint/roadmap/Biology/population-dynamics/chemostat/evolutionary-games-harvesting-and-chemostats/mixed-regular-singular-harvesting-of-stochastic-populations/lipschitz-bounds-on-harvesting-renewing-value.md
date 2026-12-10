# Lipschitz bounds on harvesting-renewing value

This page is about a stochastic population under regime switching that is harvested and renewed with bounded rates and with impulses, under a state constraint. It asks how the value function of this mixed regular–singular control problem compares at two population sizes in the same regime, and how regular it is.

Let $\Lambda(t)$ be a continuous-time Markov chain on $\mathcal{M} = \{1,\dots,m_0\}$ (environmental regimes) with generator $\Gamma = (\Gamma_{\alpha\ell})$, independent of a Brownian motion $w$. A harvested population evolves as

$$
X(t) = x + \int_0^t b(X, \Lambda)\, ds + \int_0^t \sigma(X, \Lambda)\, dw - \int_0^t f(X, C)\, ds - Y(t) + Z(t),
$$

where $b(x,\alpha)$ and $\sigma(x,\alpha)$ are the drift and noise coefficients, $C(t)$ is a regular control with values in a compact set $\mathcal{U}$ acting through the harvesting–renewing rate $f(x,c)$ (bounded-rate harvesting if $f > 0$, renewing if $f < 0$), and $Y, Z$ are nondecreasing impulsive controls for instantaneous harvesting and renewing: $Y(t)$ and $Z(t)$ are the amounts harvested and renewed instantaneously up to time $t$. Let $\lambda \ge 0$ be a state-constraint level, $\tau = \inf\{t : X(t) < \lambda\}$, and let $a_1$ be the unit price. Let $a_2, a_3$ be the unit costs of instantaneous harvesting and renewing, with $q = a_1 - a_2$ and $r = a_1 + a_3$. Let $g(x,\alpha,c) \ge 0$ be the running cost of the regular control, $p(x,\alpha,c) = a_1 f(x,c) - g(x,\alpha,c)$ the running price-minus-cost and $\delta > 0$ the discount rate. For a strategy $\Psi = (C,Y,Z)$ write $J(x,\alpha,\Psi)$ for the expectation below, where $\mathbb{E}_{x,\alpha}$ is taken with $X(0^-) = x$ and $\Lambda(0) = \alpha$. The strategy is **admissible**, $\Psi \in \mathcal{A}_{x,\alpha}$, if: $C, Y, Z$ are adapted to $\sigma\{w(s), \Lambda(s) : s \le t\}$, $C$ takes values in $\mathcal{U}$, and $Y, Z$ have nonnegative, nondecreasing, piecewise constant, right-continuous sample paths that never jump together ($\Delta Y(s)\Delta Z(s) = 0$) and do not jump at or after $\tau$ ($\Delta Y(s) = \Delta Z(s) = 0$ for $s \ge \tau$), with jump sizes $\Delta Y(s) = Y(s) - Y(s^-)$ and $\Delta Z(s) = Z(s) - Z(s^-)$; the controlled equation has a unique solution with $X(t) \ge \lambda$ for all $t \in [0,\tau]$; and $0 \le J(x,\alpha,\Psi) < \infty$. The value function, for $x \ge \lambda$ and $\alpha \in \mathcal{M}$, is

$$
V(x,\alpha) = \sup_{\Psi \in \mathcal{A}_{x,\alpha}} J(x,\alpha,\Psi), \qquad J(x,\alpha,\Psi) = \mathbb{E}_{x,\alpha}\Big[ \int_0^\tau e^{-\delta s} p(X, \Lambda, C)\, ds + \int_0^\tau e^{-\delta s} q\, dY - \int_0^\tau e^{-\delta s} r\, dZ \Big].
$$

Each payoff $J$ of an admissible strategy is finite, but their supremum $V$ can be infinite: for example, with one regime, $\lambda = 0$, $b(x) = kx$ with $k > \delta$, $\sigma = 0$ and $\mathcal{U} = \{0\}$, harvesting everything at time $T$ earns $q x e^{(k-\delta)T}$, which is unbounded in $T$. So the result below assumes that $V$ is a finite real-valued function. This holds, for example, when $b(x,\alpha) \le \delta x + K$ for a constant $K$ (see [Linear growth of harvesting-renewing value](linear-growth-of-harvesting-renewing-value.md)).

Below, $u^+ = \max\{u, 0\}$ for a real number $u$, the points $x, y$ range over $[\lambda,\infty)$, $\alpha \in \mathcal{M}$, and Lipschitz means Lipschitz in $x$ on $[\lambda,\infty)$ for each regime.

**Theorem.** Assume: (a) the coefficients $b$ and $\sigma$ are locally Lipschitz in $x$ and the controlled equation has unique nonnegative solutions; (b) $\mathcal{U}$ is compact with $0 \in \mathcal{U}$, $a_1 > a_2 > 0$, $a_3 > 0$, and $f$, $g$ are continuous and bounded with $f(\cdot, 0) = 0$; (c) for every $x \ge \lambda$ and $\alpha \in \mathcal{M}$, the class $\mathcal{A}_{x,\alpha}$ is nonempty and $V(x,\alpha)$ is finite. Then $V(x,\alpha) \ge q(x-y)^+ - r(y-x)^+ + V(y,\alpha)$ for all $x, y$, and $V$ is Lipschitz.

## Expansion

The bound holds because from $x > y$ one can harvest $x - y$ at once (earning $q$ per unit) and then follow a strategy from $y$, while from $x < y$ one can renew at cost $r$ per unit.

## Sources

- Ky Q. Tran, Bich T. N. Le, George Yin, "Harvesting of a Stochastic Population Under a Mixed Regular-Singular Control Formulation", Journal of Optimization Theory and Applications 195 (2022), 1106–1132, <https://doi.org/10.1007/s10957-022-02127-7>. Published version of arXiv:2110.14418, cited next; locators there refer to the arXiv version.
- K. Q. Tran, L. T. N. Bich, George Yin, "Harvesting of a stochastic population under a mixed regular-singular control formulation", arXiv (2021). Theorem 3.3. <https://doi.org/10.48550/arXiv.2110.14418>
