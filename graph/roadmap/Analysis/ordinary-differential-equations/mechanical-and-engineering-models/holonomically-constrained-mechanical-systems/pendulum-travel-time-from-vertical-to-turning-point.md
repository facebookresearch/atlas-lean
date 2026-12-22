# A quarter of a pendulum period from the vertical to the turning point

A frictionless pendulum of length $L>0$ moves under gravity $g>0$. Measure its angle $\theta$ in radians from the downward vertical. Release it from rest at $0<a<\pi$, so that

$$
\theta''=-\frac{g}{L}\sin\theta,\qquad \theta(0)=a,\qquad \theta'(0)=0.
$$

Let $T(a)$ be the duration of one full oscillation. On the part of the swing where $\theta$ increases, let $\tau$ be the elapsed time from the crossing of the vertical at $\theta=0$ to the next turning point at $\theta=a$. Then

$$
\tau=\frac{T(a)}{4}.
$$

## Depends on

- [Oscillation period of a pendulum released from rest](oscillation-period-of-a-pendulum-released-from-rest.md)
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md) for derivatives with respect to time.

## Proof depends on

- [Equal travel times between the pendulum’s turning points](pendulum-half-swing-times.md) gives the same duration for the swing from $a$ to $-a$ and the return.
- [Equal pendulum travel times on either side of the vertical](pendulum-return-through-the-vertical.md) splits the return into two intervals of duration $\tau$.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf#page=366), ed. 6, version 6.12 (2026), §8.3.1, p. 364 (equation of motion) and p. 366 (the symmetry argument just before the integral for the period).
