# Spherical linear interpolation (slerp) of unit quaternions

Keyframe animation interpolates orientations between unit quaternions. Linear interpolation in $\mathbb{R}^4$ cuts across the unit 3-sphere and distorts angular speed; spherical linear interpolation (slerp) interpolates along a great-circle arc on $S^3$.

**Definition.** Let $q_0, q_1$ be unit quaternions with $q_1 \ne \pm q_0$, viewed as unit vectors in $\mathbb{R}^4$, and let $\theta = \arccos(q_0 \cdot q_1) \in (0, \pi)$. For $t \in [0, 1]$,

$$
\operatorname{slerp}(q_0, q_1; t) = \frac{\sin\big((1 - t)\theta\big)}{\sin\theta}\, q_0 + \frac{\sin(t\theta)}{\sin\theta}\, q_1 .
$$

For $q_1 = q_0$, set $\operatorname{slerp}(q_0, q_0; t) = q_0$. For $q_1 = -q_0$, $\sin\theta = 0$ and the formula is undefined, since infinitely many great semicircles join opposite points on $S^3$.

**Group form.** Writing a unit quaternion $p \ne -1$ as $p = \cos\varphi + u\sin\varphi$ with $\varphi \in [0, \pi)$ and $u$ a unit pure quaternion, define $p^t = \cos(t\varphi) + u\sin(t\varphi)$. Shoemake writes slerp equivalently as

$$
\operatorname{slerp}(q_0, q_1; t) = q_0\,(q_0^{-1} q_1)^t .
$$

**Shortest-rotation convention.** Because opposite unit quaternions $q$ and $-q$ represent the same 3D rotation, implementations enforce $q_0 \cdot q_1 \ge 0$ before interpolating by replacing $q_1$ with $-q_1$ when $q_0 \cdot q_1 < 0$. Both choices interpolate between the same two orientations; enforcing $q_0 \cdot q_1 \ge 0$ keeps $\theta \le \pi/2$, hence a rotation angle of at most $\pi$.

**Boundary.** Slerp joins two key orientations. Multi-key splines built from repeated slerps (such as spherical Bézier curves) and the double-cover homomorphism from $S^3$ to $\mathrm{SO}(3)$ are separate constructions.

## Depends on

- [Unit quaternions represent rotations](../../../computational-geometry/geometric-modeling-and-rendering/unit-quaternions-represent-rotations.md)

## Proof depends on

None.

## Expansion

The following comparison is derived directly from the definition. For $q_0 = 1$ and $q_1 = \cos(\pi/4) + k\sin(\pi/4)$ (a rotation by $\pi/2$ about the $z$-axis), $\theta = \pi/4$, so at $t = 1/2$ both slerp and the normalized linear blend $(1 - t)q_0 + t q_1$ normalized to unit length give $\cos(\pi/8) + k\sin(\pi/8)$. At $t = 1/4$, however, slerp gives angle $\pi/16 \approx 0.1963$ on $S^3$, whereas the normalized linear blend gives $\arctan\big(\sin(\pi/4)/(3 + \cos(\pi/4))\big) \approx 0.1885$, traversing the same arc at nonuniform speed.

## Sources

- K. Shoemake, "Animating rotation with quaternion curves", *Computer Graphics (Proceedings of SIGGRAPH '85)* 19(3):245–254, 1985, [doi:10.1145/325165.325242](https://doi.org/10.1145/325165.325242): Section 3.3 ("Great arc in-betweening", p. 248), both formulas for Slerp with $q_1 \cdot q_2 = \cos\theta$; Section 3.4 ("Rotation geometry and topology", p. 248), opposite unit quaternions represent the same rotation; Section 4.3, spherical Bézier curves by repeated Slerp.
- E. B. Dam, M. Koch and M. Lillholm, "Quaternions, Interpolation and Animation", Technical Report DIKU-TR-98/5, Department of Computer Science, University of Copenhagen, 1998: Section 6.1.5, Equations (6.4)–(6.7) and Proposition 27 (pp. 42–43), equivalence of the group forms of Slerp.
- L. Kavan, *Real-time Skeletal Animation*, Doctoral Thesis, Czech Technical University in Prague, 2007: Section 3.2, Equation (3.2) (p. 35), Slerp formula and the $\langle p, q \rangle \ge 0$ sign convention obtained by negating one quaternion when the dot product is negative.
