# Value limit under large multiplicative noise

This page is about a stochastic population under regime switching that is harvested and renewed with bounded rates and with impulses, under a state constraint. It asks what happens to the value function of this mixed regular–singular control problem when the noise intensity grows without bound in proportion to the population size.

Let $\Lambda(t)$ be a continuous-time Markov chain on $\mathcal{M} = \{1,\dots,m_0\}$ (environmental regimes) with generator $\Gamma = (\Gamma_{\alpha\ell})$, independent of a Brownian motion $w$. A harvested population evolves as

$$
X(t) = x + \int_0^t b(X, \Lambda)\, ds + \int_0^t \sigma(X, \Lambda)\, dw - \int_0^t f(X, C)\, ds - Y(t) + Z(t),
$$

where $b(x,\alpha)$ and $\sigma(x,\alpha)$ are the drift and noise coefficients, $C(t)$ is a regular control with values in a compact set $\mathcal{U}$ acting through the harvesting–renewing rate $f(x,c)$ (bounded-rate harvesting if $f > 0$, renewing if $f < 0$), and $Y, Z$ are nondecreasing impulsive controls for instantaneous harvesting and renewing: $Y(t)$ and $Z(t)$ are the amounts harvested and renewed instantaneously up to time $t$. Let $\lambda \ge 0$ be a state-constraint level, $\tau = \inf\{t : X(t) < \lambda\}$, and let $a_1$ be the unit price. Let $a_2, a_3$ be the unit costs of instantaneous harvesting and renewing, with $q = a_1 - a_2$ and $r = a_1 + a_3$. Let $g(x,\alpha,c) \ge 0$ be the running cost of the regular control, $p(x,\alpha,c) = a_1 f(x,c) - g(x,\alpha,c)$ the running price-minus-cost and $\delta > 0$ the discount rate. For a strategy $\Psi = (C,Y,Z)$ write $J(x,\alpha,\Psi)$ for the expectation below, where $\mathbb{E}_{x,\alpha}$ is taken with $X(0^-) = x$ and $\Lambda(0) = \alpha$. The strategy is **admissible**, $\Psi \in \mathcal{A}_{x,\alpha}$, if: $C, Y, Z$ are adapted to $\sigma\{w(s), \Lambda(s) : s \le t\}$, $C$ takes values in $\mathcal{U}$, and $Y, Z$ have nonnegative, nondecreasing, piecewise constant, right-continuous sample paths that never jump together ($\Delta Y(s)\Delta Z(s) = 0$) and do not jump at or after $\tau$ ($\Delta Y(s) = \Delta Z(s) = 0$ for $s \ge \tau$), with jump sizes $\Delta Y(s) = Y(s) - Y(s^-)$ and $\Delta Z(s) = Z(s) - Z(s^-)$; the controlled equation has a unique solution with $X(t) \ge \lambda$ for all $t \in [0,\tau]$; and $0 \le J(x,\alpha,\Psi) < \infty$. The value function, for $x \ge \lambda$ and $\alpha \in \mathcal{M}$, is

$$
V(x,\alpha) = \sup_{\Psi \in \mathcal{A}_{x,\alpha}} J(x,\alpha,\Psi), \qquad J(x,\alpha,\Psi) = \mathbb{E}_{x,\alpha}\Big[ \int_0^\tau e^{-\delta s} p(X, \Lambda, C)\, ds + \int_0^\tau e^{-\delta s} q\, dY - \int_0^\tau e^{-\delta s} r\, dZ \Big].
$$

Below, $K$ and $N$ are positive constants, $b = b(x,\alpha)$, and the bounds on $b$ and $\sigma$ are required for all $x \ge \lambda$ and $\alpha \in \mathcal{M}$. $V$ is the value function for coefficients that obey these bounds with the constant $N$, and $K$ and $\beta$ stay fixed as $N$ grows. Uniformly on compacts means uniformly on $[\lambda, M] \times \mathcal{M}$ for every constant $M > \lambda$.

**Theorem.** Assume: (a) the coefficients $b$ and $\sigma$ are locally Lipschitz in $x$ and the controlled equation has unique nonnegative solutions; (b) $\mathcal{U}$ is compact with $0 \in \mathcal{U}$, $a_1 > a_2 > 0$, $a_3 > 0$, and $f$, $g$ are continuous and bounded with $f(\cdot, 0) = 0$. If $\lambda > 0$, $x\, b \le K(1 + x^2)$, $b q - \delta q(x - \lambda) \le K(x^{\beta} + 1)$ for some $\beta \in (0,1)$, and $|\sigma(x,\alpha)| \ge N x$, then $V(x,\alpha) \to q(x - \lambda)$ uniformly on compacts as $N \to \infty$. So under strong environmental noise it is asymptotically optimal to harvest everything above $\lambda$ at once.

## Expansion

The proof uses Lyapunov-type estimates showing that, with large multiplicative noise, the uncontrolled process hits $\lambda$ quickly, so waiting has no value and $V$ collapses to its immediate-harvest lower bound.

## Sources

- Ky Q. Tran, Bich T. N. Le, George Yin, "Harvesting of a Stochastic Population Under a Mixed Regular-Singular Control Formulation", Journal of Optimization Theory and Applications 195 (2022), 1106–1132, <https://doi.org/10.1007/s10957-022-02127-7>. Published version of arXiv:2110.14418, cited next; locators there refer to the arXiv version.
- K. Q. Tran, L. T. N. Bich, George Yin, "Harvesting of a stochastic population under a mixed regular-singular control formulation", arXiv (2021). Theorem 3.6. <https://doi.org/10.48550/arXiv.2110.14418>
