# Angular momentum parametrizes each simple arc family

Fix linearly independent $A,B\in\mathbb R^3$, center $O=0$ and $\mu=1$. Choose oriented orthonormal
coordinates in the plane of $A,B$ with $\det(A,B)>0$. For a simple arc $q$ from $A$ to $B$ write
$C(q)=\det(A,\dot q(0))$. Take parabolic arcs $q_0,q_1$ of types $0,1$, respectively, from $A$ to
$B$, and put $C_0=C(q_0)$ and $C_1=C(q_1)$. Then $0<-C_1<C_0$.

For each $k\in\{0,1\}$ the map $q\mapsto C(q)$ is a bijection from the simple arcs of type $k$,
with duration allowed to vary over positive times, onto the interval $D_k$ given by

$$
D_0=(-C_1,+\infty),\qquad D_1=(-C_0,0).
$$

## Depends on

- [Simple Kepler arcs and their two types](simple-kepler-arc.md)
- [Specific energy of a relative two-body state](../../../../Physics/classical-mechanics/gravitation-and-orbits/two-body-orbits-vis-viva-impulses-and-the-eccent/specific-energy.md) for the zero-energy condition.

## Proof depends on

- [The two parabolic transfers and Euler’s flight times](parabolic-transfers.md) for the two reference momenta.

## Sources

- A. Albouy and A. J. Ureña, [*How many Keplerian arcs are there between two points of spacetime?*](https://arxiv.org/abs/2302.06013v1), Celestial Mechanics and Dynamical Astronomy 135 (2023), 18, §3, first integrals after Remark 3.2, Proposition 3.4 and Corollary 3.5 (types $0$ and $1$).
