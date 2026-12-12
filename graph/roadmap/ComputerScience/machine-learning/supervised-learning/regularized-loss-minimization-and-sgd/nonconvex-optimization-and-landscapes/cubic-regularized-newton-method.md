# Global complexity of cubic-regularized Newton's method

Newton's method with a cubic regularization term finds approximate second-order stationary points of functions with Lipschitz Hessian in a number of iterations of order epsilon^{-3/2}.

**Theorem (Nesterov–Polyak cubic regularization).** Let $f : \mathbb{R}^d \to \mathbb{R}$ be twice differentiable with $L$-Lipschitz Hessian, $L > 0$, and bounded below, $f^* = \inf f > -\infty$. Fix $M \ge L$ and define the cubic-regularized Newton step

$$
x_{k+1} \in \operatorname*{arg\,min}_{y \in \mathbb{R}^d} \Bigl\{ \langle \nabla f(x_k), y - x_k \rangle + \frac12 \bigl\langle \nabla^2 f(x_k)(y - x_k), y - x_k \bigr\rangle + \frac{M}{6} \|y - x_k\|^3 \Bigr\}, \qquad r_k = \|x_{k+1} - x_k\| .
$$

Then for every $k \ge 0$:

$$
f(x_k) - f(x_{k+1}) \ge \frac{M}{12} r_k^3, \qquad \|\nabla f(x_{k+1})\| \le \frac{L + M}{2} r_k^2, \qquad \lambda_{\min}\bigl( \nabla^2 f(x_{k+1}) \bigr) \ge -\Bigl( \frac{M}{2} + L \Bigr) r_k .
$$

Consequently, for every $N \ge 1$ there is $k < N$ with $r_k \le \bigl( 12 (f(x_0) - f^*) / (M N) \bigr)^{1/3}$, and at that $k$ the point $x_{k+1}$ satisfies both

$$
\|\nabla f(x_{k+1})\| \le \frac{L + M}{2} \Bigl( \frac{12 (f(x_0) - f^*)}{M N} \Bigr)^{2/3}, \qquad \lambda_{\min}\bigl( \nabla^2 f(x_{k+1}) \bigr) \ge -\Bigl( \frac{M}{2} + L \Bigr) \Bigl( \frac{12 (f(x_0) - f^*)}{M N} \Bigr)^{1/3} .
$$

Hence, with $M$ a constant multiple of $L$, a point with $\|\nabla f\| \le \varepsilon$ and $\lambda_{\min}(\nabla^2 f) \ge -c\sqrt{L \varepsilon}$, for a numerical constant $c$, is found within $O\bigl( \sqrt{L} (f(x_0) - f^*) \varepsilon^{-3/2} \bigr)$ iterations. Every limit point $x^*$ of $(x_k)$ satisfies $\nabla f(x^*) = 0$ and $\nabla^2 f(x^*) \succeq 0$.

## Expansion

The cubic model plus $f(x_k)$ is a global upper bound of $f$ when $M \ge L$, which gives the decrease inequality. The global optimality conditions of the cubic subproblem say that $\nabla f(x_k) + \nabla^2 f(x_k)(x_{k+1} - x_k) + \frac{M}{2} r_k (x_{k+1} - x_k) = 0$ and $\nabla^2 f(x_k) + \frac{M}{2} r_k I \succeq 0$; the first, combined with the Lipschitz Hessian, bounds the gradient at $x_{k+1}$, and the second, transported from $x_k$ to $x_{k+1}$ by the Lipschitz Hessian at the cost $L r_k$, bounds the curvature at the same point $x_{k+1}$. Summing the decreases bounds $\min_k r_k$. Pages needed: the cubic upper-bound lemma from Lipschitz Hessians, the global optimality conditions of the cubic subproblem, the decrease lemma, and the gradient and curvature bounds.

## Depends on

- [Quadratic convergence of the pure Newton method](../../../../../Analysis/convex-analysis-and-variations/optimization-algorithms/newton-s-method-for-minimization/newton-quadratic-convergence.md)

## Proof depends on

- [Quadratic convergence of the pure Newton method](../../../../../Analysis/convex-analysis-and-variations/optimization-algorithms/newton-s-method-for-minimization/newton-quadratic-convergence.md)

## Sources

- Y. Nesterov and B. T. Polyak, *Cubic regularization of Newton method and its global performance*, Mathematical Programming 108, 177-205, 2006, Section 3, global efficiency estimates for nonconvex functions. <https://doi.org/10.1007/s10107-006-0706-8>
