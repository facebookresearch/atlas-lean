# Suffix averaging makes SGD rate-optimal for strongly convex problems

For strongly convex stochastic optimization, averaging only the last fraction of SGD iterates achieves the optimal O(1/T) rate without smoothness, and the last iterate does so under smoothness relative to the minimizer.

**Theorem (suffix averaging for strongly convex SGD).** Let $\mathcal{W} \subseteq \mathbb{R}^d$ be convex and closed and $F : \mathcal{W} \to \mathbb{R}$ be $\lambda$-strongly convex with minimizer $w^*$. Let stochastic subgradients $\hat g_t$ satisfy $\mathbb{E}[\hat g_t \mid w_t] \in \partial F(w_t)$ and $\mathbb{E}\|\hat g_t\|^2 \le G^2$, and run projected SGD $w_{t+1} = \Pi_{\mathcal{W}}\bigl( w_t - \eta_t \hat g_t \bigr)$ with $\eta_t = 1/(\lambda t)$.

1. For $\alpha \in (0, 1)$ such that $\alpha T$ and $(1-\alpha) T$ are integers, the suffix average $\bar w_T^{\alpha} = \frac{1}{\alpha T} \sum_{t = (1 - \alpha) T + 1}^{T} w_t$ satisfies, for every $T$,

$$
\mathbb{E}\bigl[ F(\bar w_T^{\alpha}) - F(w^*) \bigr] \le \frac{2 + 2.5 \log\frac{1}{1 - \alpha}}{\alpha} \cdot \frac{G^2}{\lambda T} .
$$

2. If in addition $F$ is $\mu$-smooth with respect to $w^*$, meaning $F(w) - F(w^*) \le \frac{\mu}{2} \|w - w^*\|^2$ for all $w \in \mathcal{W}$, then the last iterate satisfies $\mathbb{E}[F(w_T) - F(w^*)] \le 2 \mu G^2 / (\lambda^2 T)$. This condition holds when $\nabla F$ is $\mu$-Lipschitz and $w^*$ is an unconstrained stationary point; a Lipschitz gradient alone does not give it when $w^*$ lies on the boundary of $\mathcal{W}$.
3. There are $\lambda$-strongly convex nonsmooth problems on which the uniform average $\frac{1}{T} \sum_{t=1}^T w_t$ has expected suboptimality of order $\log(T) / T$.

## Expansion

The proof first shows $\mathbb{E}\|w_t - w^*\|^2 \le 4 G^2 / (\lambda^2 t)$, which together with relative smoothness gives item 2. Item 1 bounds the suboptimality of the suffix average by a telescoping argument restricted to the last $\alpha T$ rounds, where all iterates are already close to the optimum. The lower bound uses a one-dimensional strongly convex function, piecewise linear plus a strongly convex quadratic, on which early iterates overshoot. Pages needed: the squared-distance recursion for $\eta_t = 1/(\lambda t)$, the suffix telescoping inequality, and the lower-bound example.

## Depends on

- [Convergence of stochastic gradient descent](../../../../../Analysis/convex-analysis-and-variations/optimization-algorithms/gradient-descent/integral-sgd-average-sub-le.md)

## Proof depends on

- [Convergence of stochastic gradient descent](../../../../../Analysis/convex-analysis-and-variations/optimization-algorithms/gradient-descent/integral-sgd-average-sub-le.md)

## Sources

- A. Rakhlin, O. Shamir and K. Sridharan, *Making gradient descent optimal for strongly convex stochastic optimization*, Proceedings of the 29th International Conference on Machine Learning (ICML 2012), 449-456, 2012; numbering of arXiv:1109.5647v7, Theorems 1 and 5 and the lower-bound example for uniform averaging. <https://arxiv.org/abs/1109.5647v7>
