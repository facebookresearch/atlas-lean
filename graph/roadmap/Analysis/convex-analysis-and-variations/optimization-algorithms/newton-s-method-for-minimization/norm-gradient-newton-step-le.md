# One pure Newton step squares the gradient norm

Let $E$ be a real Hilbert space and let $f \colon E \to \mathbb{R}$ have a gradient $\nabla f$ that is differentiable at every point, with derivative (Hessian) $H(y)$ satisfying $\|H(y) - H(y')\| \le L \|y - y'\|$ for some real $L$. Let $m > 0$ and suppose $\langle H(x) v, v \rangle \ge m \|v\|^2$ for all $v$. If $\Delta$ solves $H(x) \Delta = -\nabla f(x)$, then

$$\|\nabla f(x + \Delta)\| \le \frac{L}{2m^2} \|\nabla f(x)\|^2.$$

Only the lower Hessian bound at $x$ itself is used. No sign condition on $L$ is assumed: when $\Delta \ne 0$ the Lipschitz bound forces $L \ge 0$, and when $\Delta = 0$ both sides vanish. The source's setting, with a Lipschitz constant $L \ge 0$, is the special case.

## Sources

- S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004 (https://web.stanford.edu/~boyd/cvxbook/), §9.5.3, eq. (9.33).
