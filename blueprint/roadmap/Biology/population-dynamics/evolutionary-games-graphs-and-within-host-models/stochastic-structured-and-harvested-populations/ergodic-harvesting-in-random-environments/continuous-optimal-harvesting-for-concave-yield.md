# Continuous optimal harvesting for concave yield

A population in a random environment is harvested at a bounded rate. The yield is a strictly concave function of the harvested amount. This page asks whether the strategy that maximizes the long-run average yield changes continuously with the population size, and how the HJB equation determines it.

Let the population density follow

$$
dX(t) = X(t)\big(\mu(X(t)) - h(t)\big)\,dt + \sigma X(t)\,dB(t), \qquad X(0) = x > 0,
$$

where $B$ is a Brownian motion and $\sigma > 0$. The per-capita growth rate $\mu$ is locally Lipschitz and decreasing, with $\mu(x) \to -\infty$ as $x \to \infty$, and $x\mu(x)$ has a unique maximum. The harvesting rate $h(t) \in [0, M]$, for a constant $M > 0$, is any process adapted to the Brownian filtration. Such a process is an admissible strategy. A stationary Markov strategy is an admissible strategy of the form $h(t) = v(X(t))$, for a measurable function $v:(0,\infty)\to[0,M]$.

The yield function is $\Phi:[0,\infty)\to[0,\infty)$. Assumption 2.2 requires three things: $\Phi$ is continuous, $\Phi(0) = 0$, and $\Phi$ has subpolynomial growth, that is, $\Phi(x)/x^n\to0$ as $x\to\infty$ for some $n\in\mathbb N$. The goal is to maximize the asymptotic yield

$$
\liminf_{T\to\infty} \frac1T \int_0^T \Phi\big(X(t)h(t)\big)\,dt .
$$

The optimal yield $\rho^*$ is the supremum (least upper bound) of the asymptotic yield over all admissible strategies. The optimal strategy is a strategy whose asymptotic yield equals $\rho^*$ with probability one.

The other notation is as follows:

- $\Phi \in C^2$ means that $\Phi$ is twice continuously differentiable on $[0,\infty)$. $\Phi$ is strictly concave when $\Phi(\alpha a + (1-\alpha) b) > \alpha\Phi(a) + (1-\alpha)\Phi(b)$ for all $a \ne b$ and $\alpha \in (0,1)$.
- $\Phi'$ is the derivative of $\Phi$, and $[\Phi']^{-1}$ is the inverse function of $\Phi'$.
- For each rate $u \in [0,M]$, $\mathcal{L}_u$ is the generator of the population harvested at constant rate $u$. It acts on twice differentiable functions $f$ by $\mathcal{L}_u f(x) = x(\mu(x) - u) f'(x) + \tfrac12 \sigma^2 x^2 f''(x)$, where $f'$ and $f''$ are the first and second derivatives of $f$.
- $\max_{u \in [0,M]} [\,\cdot\,]$ is the largest value of the bracketed expression over all rates $u$ between $0$ and $M$.
- For two numbers $a$ and $b$, $\min\{a,b\}$ is the smaller number and $\max\{a,b\}$ is the larger number.
- $V$ is the unknown function in the HJB equation, and $V^*$ is its solution. $V^*_x$ is the derivative of $V^*$ with respect to the population size $x$.

**Theorem.** Suppose the unharvested population persists, $\mu(0) - \sigma^2/2 > 0$. If $\Phi \in C^2$ is strictly concave, the optimal strategy is continuous: $v(x) = \min\{M, \max\{0, [\Phi']^{-1}(V^*_x(x))/x\}\}$, where $V^*$ solves the ergodic HJB equation $\max_{u \in [0,M]} [\mathcal{L}_u V(x) + \Phi(xu)] = \rho^*$ with $\mathcal{L}_u f = x(\mu(x) - u) f' + \tfrac12 \sigma^2 x^2 f''$.

## Expansion

Ergodic control theory gives an optimal stationary Markov strategy and a classical $C^2$ solution $V^*$ of the HJB equation with $V^*(1) = 0$ and $\rho = \rho^* > 0$. With concave yield the pointwise maximizer is interior, hence continuous.

## Sources

- Alexandru Hening, Dang H. Nguyen, Sergiu C. Ungureanu and Tak Kwong Wong, *Asymptotic harvesting of populations in random environments*, arXiv:1710.01221, Theorem t:cont (Section 3), and Theorem A.2 (Appendix A). <https://doi.org/10.48550/arXiv.1710.01221> Published version: Journal of Mathematical Biology,Vol. 78, Issue 1-2, 293-329, 2019.
