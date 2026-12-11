# Descent time for a frictionless bead

Take the downward vertical coordinate to be positive and let $g>0$ be constant gravitational acceleration. A bead starts from rest at $(0,0)$ and moves without friction along a graph $y=u(x)$ to $(a,b)$ with $a,b>0$. For a continuous track that is differentiable in the interior and has positive depth $u(x)$ for $0<x\le a$, its descent time is given, when the integral converges, by

$$
\mathcal T[u]=\int_0^a\sqrt{\frac{1+u'(x)^2}{2g\,u(x)}}\,dx,\qquad u(0)=0,\quad u(a)=b.
$$

The integrand is taken on the interior, with the time from the release point understood as the limit of the integral starting at $x=\varepsilon$ as $\varepsilon\downarrow0$. The problem is to minimize the travel time between the prescribed points.

## Depends on

- [Real square root](../../../special-functions/elementary-transcendental-functions/real-square-root/sqrt.md)
- [Lower Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Conservation of the energy function of a time-independent Lagrangian](../../../../Physics/classical-mechanics/particles-and-oscillations/noether-symmetries-and-conservation/energy-function-conservation.md): kinetic energy per unit mass is $v^2/2$ and potential energy per unit mass is $-gy$ in the downward coordinate.
- [Length of a $C^1$ curve](../../../real-functions/multivariable-calculus/length-of-a-curve/curve-length-eq-integral-norm-deriv.md): the interior graph element is $\sqrt{1+(u')^2}\,dx$, and travel time is arclength divided by speed.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 13](https://www.math.ucdavis.edu/~hunter/book/ch13.pdf#page=37), World Scientific, §13.7, Example 13.36, pp. 413–414, conservation of energy for release from rest and the travel-time functional before (13.70).
