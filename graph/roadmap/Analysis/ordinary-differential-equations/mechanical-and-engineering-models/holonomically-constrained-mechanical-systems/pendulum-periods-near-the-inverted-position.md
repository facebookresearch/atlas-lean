# Pendulum periods diverge near the inverted position

Fix the length $L>0$ of a frictionless pendulum and the gravitational acceleration $g>0$. For each release angle $a\in(0,\pi)$ measured in radians from the downward vertical, let $T(a)$ be the time for one oscillation of the solution of

$$
\theta''=-\frac{g}{L}\sin\theta,\qquad \theta(0)=a,\qquad \theta'(0)=0.
$$

Then

$$
\lim_{a\to\pi^-} T(a)=+\infty.
$$

## Depends on

- [Period integral for the nonlinear pendulum](period-integral-for-the-nonlinear-pendulum.md): the oscillation period $T(a)$ at each release angle below $\pi$.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.11, §8.3.1, p. 364 (model), p. 366 (release from rest), and p. 367, displayed one-sided limit and the paragraph following Figure 8.8.
