# Negative energy in the endpoint coordinate

Let $q$ be a simple Kepler arc with $\mu=1$ from $A$ to $B$ about $O=0$, where $A,B\in\mathbb R^3$
are linearly independent. Take oriented orthonormal coordinates in their plane with
$\Delta=\det(A,B)>0$. Write $C=\det(A,\dot q(0))$ for the signed angular momentum, $b=b(q)$ for the
endpoint coordinate and $H=\|\dot q(0)\|^2/2-1/\|A\|$ for the specific energy. Set

$$
s=\|A\|+\|B\|,\qquad c=\|B-A\|,\qquad \xi=\sqrt{s+c},\qquad \eta=\sqrt{s-c}.
$$

The negative-energy interval depends on the sign of $C$:

- For $C>0$, $H<0$ if and only if $-\xi-\eta<b<\xi-\eta$.
- For $C<0$, $H<0$ if and only if $-\xi+\eta<b<\xi+\eta$.

In each case $H=0$ precisely when $b$ equals one of the two bounds for that sign. The tests apply
only to values attained by the given arcs.

## Depends on

- [Simple Kepler arcs and their two types](simple-kepler-arc.md)
- [The endpoint coordinate of a Kepler arc](endpoint-coordinate.md)
- [Specific energy of a relative two-body state](../../../../Physics/classical-mechanics/gravitation-and-orbits/two-body-orbits-vis-viva-impulses-and-the-eccent/specific-energy.md)
- [Real square root](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Proof depends on

- [The endpoint coordinate parametrizes simple transfers](endpoint-parametrization.md) for the relation between $b$ and $C$.

## Sources

- A. Albouy and A. J. Ureña, [*How many Keplerian arcs are there between two points of spacetime?*](https://arxiv.org/abs/2302.06013v1), Celestial Mechanics and Dynamical Astronomy 135 (2023), 18, §3.6, (6)–(7), §4, (8) and §4.5 (energy intervals and their zeros; the sign there is that of $2\Delta/(\xi\eta C)$).
