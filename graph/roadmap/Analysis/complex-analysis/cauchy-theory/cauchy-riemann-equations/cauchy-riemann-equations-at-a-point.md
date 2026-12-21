# Complex differentiability implies the Cauchy–Riemann equations

Let $G \subseteq \mathbb{C}$ and $f : G \to \mathbb{C}$, and write $f(x + iy) = f(x, y)$ for real $x, y$. At a point $z_0 = x_0 + iy_0$ the partial derivatives of $f$ are the limits

$$\frac{\partial f}{\partial x}(z_0) = \lim_{x \to x_0} \frac{f(x, y_0) - f(x_0, y_0)}{x - x_0}, \qquad \frac{\partial f}{\partial y}(z_0) = \lim_{y \to y_0} \frac{f(x_0, y) - f(x_0, y_0)}{y - y_0},$$

taken over real $x$ and $y$. Suppose that $f$ is differentiable at $z_0$. Then both partial derivatives of $f$ exist at $z_0$, they satisfy the Cauchy–Riemann equation

$$\frac{\partial f}{\partial x}(z_0) = -i \, \frac{\partial f}{\partial y}(z_0),$$

and the derivative is $f'(z_0) = \frac{\partial f}{\partial x}(z_0)$. Writing $f = u + iv$ with $u$ and $v$ real-valued, the Cauchy–Riemann equation is the pair of equations $u_x(x_0, y_0) = v_y(x_0, y_0)$ and $u_y(x_0, y_0) = -v_x(x_0, y_0)$.

## Depends on

- [Complex derivative at a point](complex-derivative.md)
- [Partial derivative along a coordinate axis](../../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md): applied to the real components $u$ and $v$ where the coordinate derivatives exist.

## Related topics

- [Continuous partial derivatives satisfying the Cauchy–Riemann equations give complex differentiability](cauchy-riemann-sufficient-condition.md): a partial converse.
- [Vanishing of the Wirtinger derivative at points of complex differentiability](../../several-complex-variables/hartogs-extension-theorem/bar-deriv-eq-zero-of-differentiable-at.md): the same condition in Wirtinger form.

## Sources

- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, *A First Course in Complex Analysis*, edition 1.6 (August 2025), open textbook, <https://matthbeck.github.io/papers/complex.pdf>: Theorem 2.3.1(a), §2.3, p. 29, with the partial derivatives defined just before it on the same page; the form in terms of $u$ and $v$ is equation (2.3), p. 30.
