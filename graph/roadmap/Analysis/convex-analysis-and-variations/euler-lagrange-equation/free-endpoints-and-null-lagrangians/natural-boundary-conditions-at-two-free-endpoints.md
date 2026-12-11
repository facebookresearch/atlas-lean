# Natural boundary conditions at two free endpoints

Let $L(x,y,v)$ be a smooth real Lagrangian for curves with values in $\mathbb R^m$, and set $I(u)=\int_0^1 L(x,u(x),u'(x))\,dx$. Suppose $u\in C^2([0,1];\mathbb R^m)$ is stationary among all $C^1$ curves, with no endpoint values fixed: for every $C^1$ variation $h$ the derivative of $I(u+\varepsilon h)$ at $\varepsilon=0$ is zero. Then

$$
 L_y-\frac{d}{dx}L_v=0\quad(0<x<1),\qquad
 L_v(0,u(0),u'(0))=L_v(1,u(1),u'(1))=0.
$$

In the interior equation the two gradients are evaluated along $(x,u(x),u'(x))$.

## Depends on

- [Oriented interval integral](../../../../MeasureTheory/integration/oriented-interval-integral.md)
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Partial derivative of the Lagrangian in position](../lagrangian-partial-x.md)
- [Partial derivative of the Lagrangian in velocity](../lagrangian-partial-v.md)
- [Gradient of a function on Euclidean coordinate space](../../../../Probability/stochastic-calculus/fokker-planck-equation/grad.md): for vector-valued curves take the gradients with respect to position and velocity.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Derivative of the dot product with a fixed vector along a curve](../../../real-functions/multivariable-calculus/gradient/has-deriv-within-at-dot-product.md): integration by parts produces the boundary term $[L_v\cdot h]_0^1$.
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)
- [Euler–Lagrange equation](../euler-lagrange-equation.md): variations supported in the interior first give the Euler equation, component by component.

## Expansion

Attach the componentwise first-variation argument for vector-valued curves and the independent choices of endpoint variations in (13.72), p. 416.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 13](https://www.math.ucdavis.edu/~hunter/book/ch13.pdf#page=39), §13.7, (13.66)–(13.68), printed pp. 410–412, and (13.72) with the independent endpoint variations, p. 416.
