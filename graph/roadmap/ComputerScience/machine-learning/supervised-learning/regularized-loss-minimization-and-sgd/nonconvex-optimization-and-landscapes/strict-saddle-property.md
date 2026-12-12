# Strict saddle points and the strict saddle property

A stationary point of a $C^2$ objective is a strict saddle if its Hessian has a strictly negative eigenvalue; a function has the $(\alpha,\gamma,\varepsilon,\delta)$-strict saddle property when every point has large gradient, negative curvature, or lies near a local minimum.

Let $f : \mathbb{R}^d \to \mathbb{R}$ be twice continuously differentiable ($C^2$) with gradient $\nabla f(x)$ and symmetric Hessian $\nabla^2 f(x)$.

1. **Strict saddle point.** A point $x^* \in \mathbb{R}^d$ is a **strict saddle point** if $\nabla f(x^*) = 0$ and the minimum eigenvalue of the Hessian satisfies

    $$
    \lambda_{\min}\bigl(\nabla^2 f(x^*)\bigr) < 0.
    $$

2. **Approximate second-order stationary point.** Given $\varepsilon > 0$ and $\rho > 0$ (for a $\rho$-Hessian-Lipschitz function), a point $x \in \mathbb{R}^d$ is an **$(\varepsilon, \sqrt{\rho \varepsilon})$-second-order stationary point** if

    $$
    \|\nabla f(x)\|_2 \le \varepsilon \qquad \text{and} \qquad \lambda_{\min}\bigl(\nabla^2 f(x)\bigr) \ge -\sqrt{\rho \varepsilon}.
    $$

3. **Strict saddle property.** Given positive constants $\alpha, \gamma, \varepsilon, \delta > 0$, $f$ satisfies the **$(\alpha, \gamma, \varepsilon, \delta)$-strict saddle property** if every $x \in \mathbb{R}^d$ satisfies at least one of:
   - $\|\nabla f(x)\|_2 \ge \varepsilon$,
   - $\lambda_{\min}(\nabla^2 f(x)) \le -\gamma$, or
   - there exists a local minimizer $x^*$ with $\|x - x^*\|_2 \le \delta$ and $f$ is $\alpha$-strongly convex in the $2\delta$-neighborhood of $x^*$.

*Formalization note.* The Lean assumes $d \ge 1$ and takes the $2\delta$-neighborhood of $x^*$ to be the closed ball of radius $2\delta$ about $x^*$.

## Sources

- R. Ge, F. Huang, C. Jin, and Y. Yuan, *Escaping from saddle points — online stochastic gradient for tensor decomposition*, Proceedings of the 28th Conference on Learning Theory (COLT 2015), PMLR 40, 797–842, Definition 5. <https://proceedings.mlr.press/v40/Ge15.html>
- C. Jin, R. Ge, P. Netrapalli, S. M. Kakade, and M. I. Jordan, *How to escape saddle points efficiently*, Proceedings of the 34th International Conference on Machine Learning (ICML 2017), PMLR 70, 1724–1732, Definitions 3, 4 and 6. <https://proceedings.mlr.press/v70/jin17a.html>
