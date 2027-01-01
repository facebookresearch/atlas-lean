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

- Prove that every solution $\theta(t)$ of $\theta'' = -(g/L) \sin \theta$ with $\omega = \theta'$ conserves the energy $\frac{1}{2} \omega^2 - \frac{g}{L} \cos \theta$ (stated without proof in Lebl, 2026, ed. 6, v6.12, Section 8.3.1, p. 365).
- Prove that every solution $\theta(t)$ of $\theta'' = -(g/L) \sin \theta$ with $\omega = \theta'$ satisfies $\omega = \pm \sqrt{\frac{2g}{L} \cos \theta + C}$ along its trajectory for some constant $C$ (stated without proof in Lebl, 2026, ed. 6, v6.12, Section 8.3.1, p. 366).
- Prove that for a frictionless pendulum released from rest at $\theta(0) = a \in (0, \pi)$ and $\theta'(0) = 0$, this trajectory constant satisfies $C = -\frac{2g}{L} \cos a$ (Lebl, 2026, ed. 6, v6.12, Section 8.3.1, p. 366).
- Prove that on the rising arc where $\omega > 0$, inverting $\omega = d\theta / dt$ gives $dt / d\theta = \sqrt{\frac{L}{2g}} (\cos \theta - \cos a)^{-1/2}$ (Lebl, 2026, ed. 6, v6.12, Section 8.3.1, p. 366).
- Prove that for every cutoff $b \in (0, a)$, the integral of $dt / d\theta$ from $0$ to $b$ along the rising arc equals the travel time from $\theta = 0$ to $\theta = b$. This item and the next are the justification proposed here for the improper integral in Lebl (2026, ed. 6, v6.12, Section 8.3.1, pp. 366–367), which integrates directly up to the turning point.
- Prove that the travel time from $\theta = 0$ to $\theta = b$ tends to the travel time from $\theta = 0$ to $\theta = a$ as $b \uparrow a$, because time as a function of the angle on the rising arc, the inverse of $t \mapsto \theta(t)$, is continuous at the endpoint $\theta = a$.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.11, §8.3.1, p. 364 (model), pp. 365–366 (conserved energy and the displayed period integral for release from rest), and p. 367, opening paragraph (improper integral).
- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.12 (December 11, 2026), §8.3.1, pp. 365–367.
