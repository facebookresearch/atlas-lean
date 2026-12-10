# Integral formula for a harmonic conjugate on the plane

Let $u:\mathbb C\to\mathbb R$ be harmonic everywhere. Write $u_x$ and $u_y$ for its partial derivatives in the coordinates $z=x+iy$. A harmonic conjugate of $u$ on $\mathbb C$ is given by

$$
v(x+iy)=\int_0^y u_x(x+it)\,dt-\int_0^x u_y(t)\,dt,
\qquad x,y\in\mathbb R.
$$

Here $u_y(t)$ is evaluated at the point $t+0i$ on the real axis.

## Depends on

- [Is Harmonic On](../../not-yet-classified/amr22-problem3027/is-harmonic-on.md)
- [Harmonic conjugate](harmonic-conjugate.md)
- [Partial derivative](../../function-spaces/sobolev-embedding-theorem/partial-deriv.md)
- [Oriented interval integral](../../../MeasureTheory/integration/oriented-interval-integral.md)

## Proof depends on

- [Derivative of an interval integral at the upper endpoint](../../real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md)
- [Differentiation under the integral sign](../../../Probability/stochastic-calculus/fokker-planck-equation/integral-has-deriv-at.md)
- [Integral of a derivative on an ordered interval](../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)
- [Cauchy–Riemann criterion for complex differentiability](../../complex-analysis/several-complex-variables/hartogs-extension-theorem/differentiable-at-of-bar-deriv-eq-zero.md)

## Sources

- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, [*A First Course in Complex Analysis*](https://matthbeck.github.io/papers/complex.pdf), edition 1.6 (August 2025), §6.1, Theorem 6.1.9, p. 95. The authors credit the formula to Sheldon Axler on p. 94, note 2.
