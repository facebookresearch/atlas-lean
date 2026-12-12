# Linear convergence of minibatch SGD in the interpolation regime

When all component losses vanish at a common minimizer, minibatch SGD converges linearly, with a per-step gain that grows, up to constants, linearly in the batch size up to a critical batch size and saturating beyond it.

**Theorem (linear convergence of minibatch SGD under interpolation).** Let $L(w) = \frac1n \sum_{i=1}^n \ell_i(w)$ on $\mathbb{R}^d$, where each $\ell_i$ is nonnegative, convex and $\beta$-smooth, and the average $L$ is $\lambda$-smooth and $\alpha$-strongly convex, so that $\alpha \le \lambda$, and take $\lambda \le \beta$, as is always possible. Assume interpolation: some minimizer $w^*$ of $L$ has $\ell_i(w^*) = 0$ for every $i$. Run minibatch SGD with batches of $m \ge 1$ indices drawn afresh at each step, uniformly with replacement,

$$
w_{t+1} = w_t - \frac{\eta}{m} \sum_{j=1}^{m} \nabla \ell_{i_t^{(j)}}(w_t), \qquad \eta = \eta^*(m) = \frac{m}{\beta + \lambda (m - 1)} .
$$

Then for all $t \ge 0$,

$$
\mathbb{E}\, L(w_t) \le \frac{\lambda}{2} \bigl( 1 - \eta^*(m) \, \alpha \bigr)^{t} \, \|w_0 - w^*\|^2 .
$$

The per-step gain $\eta^*(m)\alpha$ is of order $m\alpha/\beta$ for $m \le m^* = \beta / \lambda + 1$, so one step with batch $m$ is worth of order $m$ steps with batch one (when $\beta = \lambda$ there is no improvement: $\eta^*(m) = 1/\beta$ for every $m$), and beyond $m^*$ it saturates near the rate $1 - \alpha/\lambda$ of full gradient descent. The aggregate smoothness $\lambda$ in the step size matters: for $n = 1$ and $\ell_1(w) = \frac12 (a w_1^2 + b w_2^2)$ with $0 < a < b$, a step $1/a$ would diverge along $w_2$ when $b > 2a$ and the initial component along $w_2$ is nonzero, while $\eta^*(m) \le 1/\lambda = 1/b$ here.

## Expansion

Interpolation gives $\nabla \ell_i(w^*) = 0$ for each $i$, so co-coercivity of each smooth convex $\ell_i$ bounds the second moment of the minibatch gradient by a combination of $\beta$ (one sample) and $\lambda$ (the average) applied to the full-gradient inner product; expanding $\|w_{t+1} - w^*\|^2$ and using strong convexity gives the contraction $\mathbb{E}\bigl[\|w_{t+1} - w^*\|^2 \mid w_t\bigr] \le (1 - \eta^*\alpha) \|w_t - w^*\|^2$, which is optimized at $\eta^*(m)$, and $\lambda$-smoothness of $L$ at $w^*$ converts distances into losses. Pages needed: co-coercivity of smooth convex functions at a common minimizer, the minibatch second-moment bound, the one-step contraction, and the optimization of the step size.

## Depends on

- [Linear convergence of gradient descent for strongly convex functions](../../../../../Analysis/convex-analysis-and-variations/optimization-algorithms/gradient-descent/gradient-descent-strongly-convex-linear.md)

## Proof depends on

- [Linear convergence of gradient descent for strongly convex functions](../../../../../Analysis/convex-analysis-and-variations/optimization-algorithms/gradient-descent/gradient-descent-strongly-convex-linear.md)

## Sources

- S. Ma, R. Bassily and M. Belkin, *The power of interpolation: understanding the effectiveness of SGD in modern over-parametrized learning*, Proceedings of the 35th International Conference on Machine Learning (ICML 2018), PMLR 80, 3325-3334, 2018; numbering of arXiv:1712.06559v3, Theorem 1. <https://arxiv.org/abs/1712.06559v3>
