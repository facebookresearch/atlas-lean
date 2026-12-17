# Nesterov's accelerated gradient method for smooth convex functions

Let $E$ be a real Hilbert space, let $\beta > 0$, and let $f : E \to \mathbb{R}$ be convex and differentiable, with $\beta$-Lipschitz gradient $\nabla f$ and a global minimizer $x^\star$. Let $\lambda_0 = 0$, $\lambda_t = (1 + \sqrt{1 + 4\lambda_{t-1}^2})/2$ and $\gamma_t = (1 - \lambda_t)/\lambda_{t+1}$, and from an arbitrary $x_1 = y_1$ iterate $y_{t+1} = x_t - \nabla f(x_t)/\beta$ and $x_{t+1} = (1 - \gamma_t)y_{t+1} + \gamma_ty_t$. Then for every $t \ge 1$, $f(y_t) - f(x^\star) \le 2\beta\|x_1 - x^\star\|^2/t^2$.

## Background

- [Nesterov's $O(1/k^2)$ rate for accelerated gradient descent](nesterov-accelerated-rate.md): the same rate for a different polynomial step schedule.
- [Sublinear rate of gradient descent for smooth convex functions](../gradient-descent/gradient-descent-convex-sublinear-rate.md): the $O(1/t)$ rate without acceleration.
- [Expected error of robust stochastic approximation (mirror descent SA)](../mirror-descent/integral-robust-sa-average-sub-le.md): the stochastic projected method with an i.i.d. oracle.

## Sources

- S. Bubeck, "Convex optimization: algorithms and complexity", *Foundations and Trends in Machine Learning* 8(3–4):231–357, 2015, arXiv:1405.4980, §3.7.2, Theorem 3.19
