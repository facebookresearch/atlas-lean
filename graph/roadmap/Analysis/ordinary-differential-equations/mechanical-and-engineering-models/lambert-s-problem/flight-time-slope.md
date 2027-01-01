# Range and negative slope of the simple flight time

Fix linearly independent $A,B\in\mathbb R^3$, center $O=0$, $\mu=1$ and a type $k\in\{0,1\}$.
Let $I_k$ be the set of endpoint coordinates $b(q)$ of simple arcs $q$ of type $k$ from $A$ to $B$.

There is a function $\tau_k:I_k\to(0,+\infty)$ assigning to $b(q)$ the duration of $q$.
It takes every positive real value and has strictly negative derivative throughout $I_k$:

$$
\frac{d\tau_k}{db}(b)<0\qquad (b\in I_k).
$$

## Depends on

- [Simple Kepler arcs and their two types](simple-kepler-arc.md)
- [The endpoint coordinate of a Kepler arc](endpoint-coordinate.md)
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [The endpoint coordinate parametrizes simple transfers](endpoint-parametrization.md)
- [Lambert’s theorem along a continuous family of arcs](lambert-time-invariance.md)

## Sources

- A. Albouy and A. J. Ureña, [*How many Keplerian arcs are there between two points of spacetime?*](https://arxiv.org/abs/2302.06013v1), Celestial Mechanics and Dynamical Astronomy 135 (2023), 18, Theorem 2.2 (existence for each positive time), Corollary 4.6 (coordinate), §§8.1–8.2 with Propositions 7.3 and 7.7 (sign of the first derivative in $b$ for types $0$ and $1$, respectively).
