# Bang-bang optimal harvesting for convex yield

A population in a random environment is harvested at a bounded rate. The yield is a convex, not only linear, function of the harvested amount. This page asks what form the strategy that maximizes the long-run average yield takes.

Let the population density follow

$$
dX(t) = X(t)\big(\mu(X(t)) - h(t)\big)\,dt + \sigma X(t)\,dB(t), \qquad X(0) = x > 0,
$$

where $B$ is a Brownian motion and $\sigma > 0$. The per-capita growth rate $\mu$ is locally Lipschitz and decreasing, with $\mu(x) \to -\infty$ as $x \to \infty$. The harvesting rate $h(t) \in [0, M]$, for a constant $M > 0$, is any process adapted to the Brownian filtration. Such a process is an admissible strategy. A stationary Markov strategy is an admissible strategy of the form $h(t) = v(X(t))$, for a measurable function $v:(0,\infty)\to[0,M]$. The yield function is $\Phi:[0,\infty)\to[0,\infty)$, and the goal is to maximize the asymptotic yield

$$
\liminf_{T\to\infty} \frac1T \int_0^T \Phi\big(X(t)h(t)\big)\,dt .
$$

The optimal yield $\rho^*$ is the supremum (least upper bound) of the asymptotic yield over all admissible strategies. The optimal strategy is a strategy whose asymptotic yield equals $\rho^*$ with probability one.

The definitions for the yield function are as follows:

- $\Phi \in C^1$ means that $\Phi$ is continuously differentiable on $[0,\infty)$, with derivative $\Phi'$.
- $\Phi$ is weakly convex when $\Phi(\alpha a + (1-\alpha) b) \le \alpha\Phi(a) + (1-\alpha)\Phi(b)$ for all $a, b \ge 0$ and $\alpha \in (0,1)$.
- $\Phi$ grows at most polynomially when it is bounded by a polynomial in its argument.

The optimal strategy is bang-bang when, at each population size, it harvests at rate $0$ or at the maximal rate $M$. It has a single threshold $x^* \in (0,\infty)$ when it is the stationary Markov strategy $v(x) = 0$ for $x \le x^*$ and $v(x) = M$ for $x > x^*$.

**Theorem.** Suppose the unharvested population persists, $\mu(0) - \sigma^2/2 > 0$. If $\Phi \in C^1$ is weakly convex and grows at most polynomially, the optimal strategy is again bang-bang (harvest at rate $0$ or $M$), and it has a single threshold $x^*$ as above if moreover $G(x) = \Phi(xM)\big(1 - \tfrac{2}{\sigma^2}\mu(x)\big) - xM\,\Phi'(xM)$ has a unique extreme point in $(0,\infty)$, which is a minimum.

## Sources

- Alexandru Hening, Dang H. Nguyen, Sergiu C. Ungureanu and Tak Kwong Wong, *Asymptotic harvesting of populations in random environments*, arXiv:1710.01221, Theorem t:mainvex (Section 3). <https://doi.org/10.48550/arXiv.1710.01221> Published version: Journal of Mathematical Biology,Vol. 78, Issue 1-2, 293-329, 2019.
