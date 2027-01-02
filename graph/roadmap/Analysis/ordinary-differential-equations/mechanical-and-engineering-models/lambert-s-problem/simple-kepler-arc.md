# Simple Kepler arcs and their two types

Let $A,B\in\mathbb R^3$ be linearly independent position vectors from the attracting center $O=0$.
Orient their plane so that $\Delta=\det(A,B)>0$ in an oriented orthonormal basis. Write $\theta\in(0,\pi)$
for the smaller angle between them.

For $\mu>0$ take a planar Kepler arc of duration $\tau>0$ from $A$ to $B$. Its position $q$ avoids $O$,
with $q(0)=A$, $q(\tau)=B$ and $\ddot q=-\mu q/\|q\|^3$ on $[0,\tau]$. Use the planar arc convention of
two-sided position and velocity derivatives at both ends. Arcs are compared by duration and position
on that interval, not by extensions outside it.

An arc is **simple** if it sweeps less than a full turn. Its type $k$ counts completed half-turns:

- Type $0$: the continuous polar angle increases by $\theta$.
- Type $1$: the continuous polar angle decreases by $2\pi-\theta$.

## Depends on

- [Premises of a planar Kepler arc on a time interval](../../../../Physics/classical-mechanics/gravitation-and-orbits/two-body-orbits-vis-viva-impulses-and-the-eccent/is-planar-kepler-arc.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)

## Proof depends on

## Sources

- A. Albouy, [*Lambert’s Theorem: Geometry or Dynamics?*](https://arxiv.org/abs/1711.03049v3), Celestial Mechanics and Dynamical Astronomy 131 (2019), 40, §1, Definitions 1–2 and §2, Remark 6 (restriction up to time translation and the two senses, in units with $\mu=1$).
- A. Albouy and A. J. Ureña, [*How many Keplerian arcs are there between two points of spacetime?*](https://arxiv.org/abs/2302.06013v1), Celestial Mechanics and Dynamical Astronomy 135 (2023), 18, §2.1 and Corollary 3.5 (half-turn convention and signs for $\Delta>0$).
- [Planar Kepler-arc premises](../../../../Physics/classical-mechanics/gravitation-and-orbits/two-body-orbits-vis-viva-impulses-and-the-eccent/is-planar-kepler-arc.md) for the equation with general $\mu$ and the endpoint derivative convention.
- E. R. Lancaster and R. C. Blanchard, [*A Unified Form of Lambert’s Theorem*](https://ntrs.nasa.gov/api/citations/19690027552/downloads/19690027552.pdf), NASA TN D-5368 (1969), pp. 1–2 and p. 5, (19) (inverse-square field, gravitational parameter and the two ranges of transfer angle).
