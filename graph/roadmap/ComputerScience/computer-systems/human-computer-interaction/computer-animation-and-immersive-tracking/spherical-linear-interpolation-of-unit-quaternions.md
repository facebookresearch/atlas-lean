# Spherical linear interpolation (slerp) of unit quaternions

Keyframe animation interpolates orientations between unit quaternions. Linear interpolation in $\mathbb{R}^4$ cuts across the unit 3-sphere and distorts angular speed; spherical linear interpolation (slerp) interpolates along a great-circle arc on $S^3$.

**Definition.** Let $q_0, q_1$ be unit quaternions with $q_1 \ne \pm q_0$, viewed as unit vectors in $\mathbb{R}^4$, and let $\theta = \arccos(q_0 \cdot q_1) \in (0, \pi)$. For $t \in [0, 1]$,

$$
\operatorname{slerp}(q_0, q_1; t) = \frac{\sin\big((1 - t)\theta\big)}{\sin\theta}\, q_0 + \frac{\sin(t\theta)}{\sin\theta}\, q_1 .
$$

For $q_1 = q_0$, set $\operatorname{slerp}(q_0, q_0; t) = q_0$. For $q_1 = -q_0$, $\sin\theta = 0$ and the formula is undefined, since infinitely many great semicircles join opposite points on $S^3$.

**Group form.** Writing a unit quaternion $p \ne -1$ as $p = \cos\varphi + u\sin\varphi$ with $\varphi \in [0, \pi)$ and $u$ a unit pure quaternion, define $p^t = \cos(t\varphi) + u\sin(t\varphi)$. Slerp is equivalently written as

$$
\operatorname{slerp}(q_0, q_1; t) = q_0\,(q_0^{-1} q_1)^t .
$$

**Shortest-rotation convention.** Because opposite unit quaternions $q$ and $-q$ represent the same 3D rotation, implementations enforce $q_0 \cdot q_1 \ge 0$ before interpolating by replacing $q_1$ with $-q_1$ when $q_0 \cdot q_1 < 0$. Both choices interpolate between the same two orientations; enforcing $q_0 \cdot q_1 \ge 0$ keeps $\theta \le \pi/2$, hence a rotation angle of at most $\pi$.

**Boundary.** Slerp joins two key orientations. Multi-key splines built from repeated slerps (such as spherical Bézier curves) and the double-cover homomorphism from $S^3$ to $\mathrm{SO}(3)$ are separate constructions.

## Depends on

- [Unit quaternions represent rotations](../../../computational-geometry/geometric-modeling-and-rendering/unit-quaternion-conjugation-is-onto-so-3.md)
- [Rot Matrix neg](../../../../Geometry/euclidean-geometry/isometries-and-symmetry/unit-quaternions-and-rotations-of-space/quaternion-rotation/rot-matrix-neg.md)

## Proof depends on

None.

## Sources

- K. Shoemake, "Animating rotation with quaternion curves", *Computer Graphics (Proceedings of SIGGRAPH '85)* 19(3):245–254, 1985, [doi:10.1145/325165.325242](https://doi.org/10.1145/325165.325242): Section 3.3 ("Great arc in-betweening", p. 248), both formulas for Slerp with $q_1 \cdot q_2 = \cos\theta$; Section 3.4 ("Rotation geometry and topology", p. 248), opposite unit quaternions represent the same rotation; Section 4.3, spherical Bézier curves by repeated Slerp.
- L. Kavan, *Real-time Skeletal Animation*, Doctoral Thesis, Czech Technical University in Prague, 2007: Section 3.2, Equation (3.2) (p. 35), Slerp formula and the $\langle p, q \rangle \ge 0$ sign convention by negating one quaternion when the dot product is negative; Section 4.2 (p. 50), group form $p(p^* q)^t$ under $\langle p, q \rangle \ge 0$.
- L. Kavan, S. Collins, J. Žára and C. O'Sullivan, "Geometric skinning with approximate dual quaternion blending", *ACM Transactions on Graphics* 27(4), Article 105, 2008, [doi:10.1145/1409625.1409627](https://doi.org/10.1145/1409625.1409627): Section 3.4, group form of Slerp under $\langle q_1, q_2 \rangle \ge 0$ enforced by negating one quaternion.
- E. B. Dam, M. Koch and M. Lillholm, "Quaternions, Interpolation and Animation", Technical Report DIKU-TR-98/5, Department of Computer Science, University of Copenhagen, 1998 (supplementary exposition): Section 6.1.5, Equations (6.4)–(6.7) and Proposition 27 (pp. 42–43), equivalence of the group forms of Slerp.
