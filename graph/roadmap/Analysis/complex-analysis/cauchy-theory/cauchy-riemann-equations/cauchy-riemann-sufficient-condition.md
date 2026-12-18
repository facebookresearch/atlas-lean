# Continuous partial derivatives satisfying the Cauchy–Riemann equations give complex differentiability

Let $G \subseteq \mathbb{C}$ and $f : G \to \mathbb{C}$, write $f(x + iy) = f(x, y)$ for real $x, y$, and let $z_0 = x_0 + iy_0$. Suppose that the partial derivatives $\frac{\partial f}{\partial x}$ and $\frac{\partial f}{\partial y}$ (limits of difference quotients in the real variables $x$ and $y$, as in [Complex differentiability implies the Cauchy–Riemann equations](cauchy-riemann-equations-at-a-point.md)) exist at every point of some open disk centred at $z_0$, and that both are continuous at $z_0$. If

$$\frac{\partial f}{\partial x}(z_0) = -i \, \frac{\partial f}{\partial y}(z_0),$$

then $f$ is differentiable at $z_0$.

## Depends on

- [Complex derivative at a point](complex-derivative.md)
- [Complex differentiability implies the Cauchy–Riemann equations](cauchy-riemann-equations-at-a-point.md): the partial derivatives and the Cauchy–Riemann equation.
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)

## Proof depends on

- [Mean value theorem for real functions](../../../real-functions/differential-calculus/rolle-s-theorem-and-the-mean-value-theorem/mean-value-theorem.md): applied to the real and imaginary parts of $f$ in the variable $y$.

## Related topics

- [Cauchy–Riemann criterion for complex differentiability](../../several-complex-variables/hartogs-extension-theorem/differentiable-at-of-bar-deriv-eq-zero.md): the version that assumes real differentiability and a vanishing Wirtinger derivative.
- [Looman–Menchoff theorem](../looman-menchoff.md): on an open set, continuity of $f$ with the Cauchy–Riemann equations at every point is enough.

## Sources

- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, *A First Course in Complex Analysis*, edition 1.6 (August 2025), open textbook, <https://matthbeck.github.io/papers/complex.pdf>: Theorem 2.3.1(b), §2.3, p. 29; the proof is on pp. 31–32.
