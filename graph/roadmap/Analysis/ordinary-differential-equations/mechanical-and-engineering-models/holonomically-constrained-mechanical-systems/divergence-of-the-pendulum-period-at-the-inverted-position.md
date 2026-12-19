# The pendulum period diverges as the release angle approaches the inverted position

Fix the length $L>0$ of a frictionless pendulum and the gravitational acceleration $g>0$. Measure the angle $\theta$ in radians from the downward vertical. For $0<a<\pi$, let $T(a)$ be the time for one complete oscillation of the motion

$$
\theta''(t)=-\frac{g}{L}\sin\theta(t),\qquad \theta(0)=a,\qquad \theta'(0)=0.
$$

Then

$$
\lim_{a\to\pi^-}T(a)=+\infty.
$$

In other words, for every $M>0$ there is a $\delta>0$ such that $T(a)>M$ for all $0<a<\pi$ with $\pi-a<\delta$.

## Depends on

- [Oscillation period of a pendulum released from rest](oscillation-period-of-a-pendulum-released-from-rest.md)
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md) for differentiation with respect to time.

## Proof depends on

- [The pendulum period as a complete elliptic integral](pendulum-period-in-elliptic-integral-form.md) at modulus $k=\sin(a/2)$.
- [A logarithmic lower bound for the complete elliptic integral of the first kind](logarithmic-lower-bound-for-the-complete-elliptic-integral.md) with complementary modulus $k'=\cos(a/2)$.

## Sources

- J. Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf#page=367), ed. 6, version 6.12, §8.3.1, pp. 364 and 366 (equation and release from rest), p. 367 (one-sided limit after Figure 8.8).
