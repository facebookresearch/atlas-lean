# The two parabolic transfers and Euler’s flight times

Let $A,B\in\mathbb R^3$ be linearly independent, with center $O=0$ and $\mu=1$. Use oriented
orthonormal coordinates in their plane with $\Delta=\det(A,B)>0$. Put

$$
s=\|A\|+\|B\|,\qquad c=\|B-A\|,\qquad \xi=\sqrt{s+c},\qquad \eta=\sqrt{s-c}.
$$

For each $k\in\{0,1\}$ there is exactly one simple parabolic arc from $A$ to $B$ of type $k$,
where parabolic means that the specific energy is zero. The two durations are

$$
T_0=\frac{\xi^3-\eta^3}{6},\qquad T_1=\frac{\xi^3+\eta^3}{6}.
$$

For position $q$ the signed angular momentum is $\det(A,\dot q(0))$. Its values on the two arcs are

$$
C_0=\frac{2\Delta}{\sqrt{s^2-c^2}\,(\xi-\eta)},\qquad
C_1=-\frac{2\Delta}{\sqrt{s^2-c^2}\,(\xi+\eta)}.
$$

## Depends on

- [Simple Kepler arcs and their two types](simple-kepler-arc.md)
- [Specific energy of a relative two-body state](../../../../Physics/classical-mechanics/gravitation-and-orbits/two-body-orbits-vis-viva-impulses-and-the-eccent/specific-energy.md)
- [Real square root](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Proof depends on

- [Lambert’s theorem along a continuous family of arcs](lambert-time-invariance.md)

## Sources

- A. Albouy and A. J. Ureña, [*How many Keplerian arcs are there between two points of spacetime?*](https://arxiv.org/abs/2302.06013v1), Celestial Mechanics and Dynamical Astronomy 135 (2023), 18, formulas (1)–(2) after Theorem 2.2, §3.6, (7) and §8.1.
- A. Albouy, [*Lambert’s Theorem: Geometry or Dynamics?*](https://arxiv.org/abs/1711.03049v3), Celestial Mechanics and Dynamical Astronomy 131 (2019), 40, §1 after (2) and §3, (5) (energy convention and signed angular momentum).
