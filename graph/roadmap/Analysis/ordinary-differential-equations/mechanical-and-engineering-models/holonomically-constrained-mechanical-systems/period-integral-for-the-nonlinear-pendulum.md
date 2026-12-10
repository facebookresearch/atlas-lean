# Period integral for the nonlinear pendulum

For a frictionless pendulum of length $L>0$ under gravitational acceleration $g>0$, let $\theta(t)$ be the angular displacement from the downward vertical, in radians. Suppose that $\theta''=-(g/L)\sin\theta$, with $\theta(0)=a$, $\theta'(0)=0$ and $0<a<\pi$. The time $T(a)$ for one complete oscillation is

$$
T(a)=4\sqrt{\frac{L}{2g}}\int_0^a \frac{du}{\sqrt{\cos u-\cos a}}.
$$

The integral is improper at $a$: its upper endpoint is approached from below.

## Depends on

- [Is Periodic Orbit](../../lyapunov-s-direct-method/is-periodic-orbit.md): the period is that of the motion in the angle–angular velocity plane.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Real square root](../../../special-functions/elementary-transcendental-functions/real-square-root/sqrt.md)
- [Oriented interval integral](../../../../MeasureTheory/integration/oriented-interval-integral.md): integration up to a cutoff $b<a$ before passing to the limit $b\uparrow a$.

## Proof depends on

- [Quarter-period of a pendulum released from rest](quarter-period-of-a-pendulum-released-from-rest.md)
- [Integral of a derivative on an ordered interval](../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): the travel time is obtained by integrating the derivative of time with respect to angle.

## Expansion

Attach the released-from-rest energy identity relating angular speed to angle, and the reciprocal derivative on the rising branch, used in Lebl, §8.3.1, pp. 365–366.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.11, §8.3.1, p. 364 (model), pp. 365–366 (conserved energy and the displayed period integral for release from rest), and p. 367, opening paragraph (improper integral).
