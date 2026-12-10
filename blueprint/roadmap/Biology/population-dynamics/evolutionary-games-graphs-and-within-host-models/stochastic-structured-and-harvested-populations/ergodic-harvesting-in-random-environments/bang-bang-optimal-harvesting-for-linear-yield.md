# Bang-bang optimal harvesting for linear yield

A population in a random environment is harvested at a bounded rate, and the yield equals the harvested amount. This page asks which harvesting strategy maximizes the long-run average yield. It also asks how that yield compares with the deterministic maximum sustainable yield.

Let the population density follow

$$
dX(t) = X(t)\big(\mu(X(t)) - h(t)\big)\,dt + \sigma X(t)\,dB(t), \qquad X(0) = x > 0,
$$

where $B$ is a Brownian motion and $\sigma > 0$. The per-capita growth rate $\mu$ is locally Lipschitz and decreasing, with $\mu(x) \to -\infty$ as $x \to \infty$, and $x\mu(x)$ has a unique maximum. The harvesting rate $h(t) \in [0, M]$, for a constant $M > 0$, is any process adapted to the Brownian filtration. Such a process is an admissible strategy. A stationary Markov strategy is an admissible strategy of the form $h(t) = v(X(t))$, for a measurable function $v:(0,\infty)\to[0,M]$. With the linear yield $\Phi(x) = x$, the goal is to maximize the asymptotic yield

$$
\liminf_{T\to\infty} \frac1T \int_0^T \Phi\big(X(t)h(t)\big)\,dt .
$$

For a set of real numbers, $\sup$ denotes its least upper bound (supremum). The optimal yield $\rho^*$ is the supremum of the asymptotic yield over all admissible strategies $h$. A strategy is optimal, and achieves $\rho^*$ almost surely against every admissible strategy, when two things hold with probability one: its asymptotic yield equals $\rho^*$, and no admissible strategy has a larger asymptotic yield. The quantity $\sup_{x \ge 0} x\mu(x)$ is the least upper bound of the values $x\mu(x)$ over all $x \ge 0$. It is the deterministic maximum sustainable yield.

**Theorem.** Suppose the unharvested population persists, $\mu(0) - \sigma^2/2 > 0$. For the linear yield $\Phi(x) = x$, there is a threshold $x^* \in (0,\infty)$ such that the optimal strategy is the stationary Markov bang-bang control $v(x) = 0$ for $x \le x^*$ and $v(x) = M$ for $x > x^*$; it achieves the optimal yield $\rho^*$ almost surely against every admissible strategy, and $\rho^* \le \sup_{x \ge 0} x\mu(x)$, the deterministic maximum sustainable yield.

## Expansion

Ergodic control theory gives an optimal stationary Markov strategy and a classical $C^2$ solution $V^*$ of the HJB equation with $V^*(1) = 0$ and $\rho = \rho^* > 0$. For linear yield the maximized expression is affine in $u$ with coefficient $x(1 - V^*_x(x))$, so the optimum is $u = M$ where $V^*_x < 1$ and $u = 0$ where $V^*_x > 1$; an analysis of the first-order ODE for $V^*_x$ bounds the number and direction of its crossings of the level $1$, which yields a single threshold. The bound by the deterministic MSY says environmental noise cannot increase the long-run harvest.

## Sources

- Alexandru Hening, Dang H. Nguyen, Sergiu C. Ungureanu and Tak Kwong Wong, *Asymptotic harvesting of populations in random environments*, arXiv:1710.01221, Theorem t:main (Section 2), and Theorems A.1 and A.2 (Appendix A). <https://doi.org/10.48550/arXiv.1710.01221> Published version: Journal of Mathematical Biology,Vol. 78, Issue 1-2, 293-329, 2019.
