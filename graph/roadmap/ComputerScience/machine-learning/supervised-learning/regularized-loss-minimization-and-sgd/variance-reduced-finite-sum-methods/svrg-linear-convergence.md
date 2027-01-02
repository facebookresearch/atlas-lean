# Linear convergence of stochastic variance-reduced gradient (SVRG)

Stochastic variance-reduced gradient converges linearly on strongly convex finite sums, with total gradient complexity $O((n + L/\mu) \log(1/\varepsilon))$.

**Theorem (SVRG).** Let $F(w) = \frac1n \sum_{i=1}^n f_i(w)$ on $\mathbb{R}^d$ with every $f_i$ convex and $L$-smooth and $F$ $\mu$-strongly convex with minimizer $w^*$. SVRG runs epochs $s = 1, 2, \dots$: with snapshot $\tilde w = \tilde w_{s-1}$ and full gradient $\tilde g = \nabla F(\tilde w)$, set $w_0 = \tilde w$ and for $t = 1, \dots, m$ pick $i_t$ uniformly from $\{1, \dots, n\}$, independently of the past, and update

$$
w_t = w_{t-1} - \eta \bigl( \nabla f_{i_t}(w_{t-1}) - \nabla f_{i_t}(\tilde w) + \tilde g \bigr),
$$

then let $\tilde w_s$ be a uniformly random element of $w_0, \dots, w_{m-1}$. If $0 < \eta < 1/(4L)$ and $m$ is large enough that

$$
\alpha = \frac{1}{\mu \eta (1 - 2 L \eta) m} + \frac{2 L \eta}{1 - 2 L \eta} < 1,
$$

then $\mathbb{E}\bigl[ F(\tilde w_s) - F(w^*) \bigr] \le \alpha^s \bigl( F(\tilde w_0) - F(w^*) \bigr)$ for all $s \ge 0$. With $\eta = 0.1/L$ and $m$ of order $L/\mu$, an $\varepsilon$-accurate solution in expectation costs $O\bigl( (n + L/\mu) \log(1/\varepsilon) \bigr)$ component gradient evaluations.

## Expansion

The variance-reduced estimator is unbiased and its second moment is bounded by $4L\bigl( F(w_{t-1}) - F(w^*) + F(\tilde w) - F(w^*) \bigr)$, using smoothness and convexity of each $f_i$ through the inequality $\|\nabla f_i(w) - \nabla f_i(w^*)\|^2 \le 2L(f_i(w) - f_i(w^*) - \langle \nabla f_i(w^*), w - w^* \rangle)$. Summing the one-step distance recursion over an epoch and using strong convexity gives the contraction factor $\alpha$. Pages needed: the component-gradient variance bound, the one-step recursion, the epoch summation with random output, and the complexity calculation.

## Depends on

- [Linear convergence of gradient descent for strongly convex functions](../../../../../Analysis/convex-analysis-and-variations/optimization-algorithms/gradient-descent/gradient-descent-strongly-convex-linear.md)

## Proof depends on

- [Linear convergence of gradient descent for strongly convex functions](../../../../../Analysis/convex-analysis-and-variations/optimization-algorithms/gradient-descent/gradient-descent-strongly-convex-linear.md)

## Sources

- R. Johnson and T. Zhang, *Accelerating stochastic gradient descent using predictive variance reduction*, Advances in Neural Information Processing Systems 26 (NeurIPS 2013), 315-323, 2013, Theorem 1. [proceedings.neurips.cc](https://proceedings.neurips.cc/paper/2013/hash/ac1dd209cbcc5e5d1c6e28598e8cbbe8-Abstract.html)
