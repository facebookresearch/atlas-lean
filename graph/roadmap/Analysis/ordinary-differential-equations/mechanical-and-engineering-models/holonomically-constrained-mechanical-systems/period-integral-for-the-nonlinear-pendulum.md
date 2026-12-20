# Period integral for the nonlinear pendulum

For a frictionless pendulum of length $L>0$ under gravitational acceleration $g>0$, let $\theta(t)$ be the angular displacement from the downward vertical, in radians. Suppose that $\theta''=-(g/L)\sin\theta$, with $\theta(0)=a$, $\theta'(0)=0$ and $0<a<\pi$. The time $T(a)$ for one complete oscillation is

$$
T(a)=4\sqrt{\frac{L}{2g}}\int_0^a \frac{du}{\sqrt{\cos u-\cos a}}.
$$

The integral denotes the limit, as $b$ increases to $a$ through $0<b<a$, of the ordinary integrals with upper endpoint $b$ and the same integrand.

## Depends on

- [Oscillation period of a pendulum released from rest](oscillation-period-of-a-pendulum-released-from-rest.md)
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Real square root](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)
- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md): integration up to a cutoff $b<a$ before passing to the limit $b\uparrow a$.

## Proof depends on

- [A quarter of a pendulum period from the vertical to the turning point](pendulum-travel-time-from-vertical-to-turning-point.md)
- [Inverse function theorem](../../../calculus-in-normed-spaces/inverse-function-theorem.md): on the open rising arc, the derivative of time with respect to angle is the reciprocal of angular velocity.
- [Integral of a derivative on an ordered interval](../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): the travel time is obtained by integrating the derivative of time with respect to angle.

## Expansion

Attach the pendulum energy identity for release from rest and the endpoint passage from truncated travel times to the turning point in Lebl, §8.3.1, pp. 365–367.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.11, §8.3.1, p. 364 (model), pp. 365–366 (conserved energy and the displayed period integral for release from rest), and p. 367, opening paragraph (improper integral).
