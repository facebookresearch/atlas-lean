# Pendulum periods diverge near the inverted position

Fix the length $L>0$ of a frictionless pendulum and the gravitational acceleration $g>0$. For each release angle $a\in(0,\pi)$ measured in radians from the downward vertical, let $T(a)$ be the time for one oscillation of the solution of

$$
\theta''=-\frac{g}{L}\sin\theta,\qquad \theta(0)=a,\qquad \theta'(0)=0.
$$

Then

$$
\lim_{a\to\pi^-} T(a)=+\infty.
$$

Equivalently, for each $M>0$ there is a $\delta>0$ such that $T(a)>M$ whenever $0<a<\pi$ and $\pi-\delta<a$.

## Depends on

- [Oscillation period of a pendulum released from rest](oscillation-period-of-a-pendulum-released-from-rest.md)

## Expansion

Supply a proof of the one-sided divergence of the physical period stated in Lebl, §8.3.1, p. 367, after Figure 8.8.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.11, §8.3.1, p. 364 (model), p. 366 (release from rest), and p. 367, displayed one-sided limit and the paragraph following Figure 8.8.
