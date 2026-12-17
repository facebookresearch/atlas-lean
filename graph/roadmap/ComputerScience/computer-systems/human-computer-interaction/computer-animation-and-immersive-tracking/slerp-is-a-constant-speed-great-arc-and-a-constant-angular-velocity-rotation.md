# Slerp traverses a great arc at constant speed and rotates at constant angular velocity

Spherical linear interpolation moves an orientation along a single fixed axis at constant angular speed. This theorem records the geometric and rotational properties of the curve.

**Statement.** Let $q_0, q_1$ be unit quaternions with $q_1 \ne \pm q_0$, $\theta = \arccos(q_0 \cdot q_1) \in (0, \pi)$, and $\gamma(t) = \operatorname{slerp}(q_0, q_1; t)$ for $t \in [0, 1]$. Write $\bar{q}$ for the quaternion conjugate. Then:

1. $\|\gamma(t)\| = 1$ for all $t \in [0, 1]$, $\gamma(0) = q_0$, and $\gamma(1) = q_1$;
2. $\bar{q}_0 q_1 = \cos\theta + u\sin\theta$ for a unique unit pure quaternion $u$, and

    $$
    \gamma(t) = q_0(\cos t\theta + u\sin t\theta) = q_0(\bar{q}_0 q_1)^t ;
    $$

3. $\gamma(s) \cdot \gamma(t) = \cos\big((t - s)\theta\big)$ for all $0 \le s \le t \le 1$, so $\gamma$ traverses the minor great-circle arc from $q_0$ to $q_1$ on $S^3$ at constant speed $\theta$;
4. writing $R(q)$ for the rotation $v \mapsto qv\bar{q}$ of $\mathbb{R}^3$,

    $$
    R\big(\gamma(t)\big) = R(q_0)\,\mathrm{Rot}(u, 2t\theta),
    $$

    where $\mathrm{Rot}(u, \alpha)$ is the rotation by angle $\alpha$ about $u$: the orientation turns at constant angular velocity $2\theta$ about the body-frame axis $u$ (that is, $R(q_0)u$ in world coordinates);
5. replacing $q_1$ by $-q_1$ replaces $\theta$ by $\pi - \theta$ and the rotation angle $2\theta$ by $2\pi - 2\theta$; hence $q_0 \cdot q_1 \ge 0$ holds if and only if the interpolated rotation turns through an angle of at most $\pi$.

**Proof sketch.** Set $w = (q_1 - \cos\theta\, q_0)/\sin\theta$, a unit vector in $\mathbb{R}^4$ orthogonal to $q_0$. Expanding the definition with

$$
\sin\big((1 - t)\theta\big) = \sin\theta\cos(t\theta) - \cos\theta\sin(t\theta)
$$

gives $\gamma(t) = \cos(t\theta)\,q_0 + \sin(t\theta)\,w$, from which parts 1 and 3 follow immediately since $q_0 \cdot w = 0$ and $\|q_0\| = \|w\| = 1$ (matching the constant-speed property in [Great Circle Curve speed](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/geodesics-of-the-round-sphere/great-circle-curve-speed.md)). For part 2, $\bar{q}_0 q_1$ has unit norm and real part $q_0 \cdot q_1 = \cos\theta \in (-1, 1)$, so its imaginary part has norm $\sin\theta > 0$ and defines the unique unit pure quaternion $u$; then $q_1 = q_0(\cos\theta + u\sin\theta)$ forces $q_0 u = w$, giving $\gamma(t) = q_0(\cos t\theta + u\sin t\theta)$. Part 4 follows because $R$ is a group homomorphism and $R(\cos\beta + u\sin\beta) = \mathrm{Rot}(u, 2\beta)$. Part 5 follows from $(-q_1) \cdot q_0 = -\cos\theta = \cos(\pi - \theta)$.

## Depends on

- [Spherical linear interpolation (slerp) of unit quaternions](spherical-linear-interpolation-of-unit-quaternions.md)
- [Unit quaternions represent rotations](../../../computational-geometry-and-graphics/computer-graphics-and-geometric-modeling/geometric-modeling-and-rendering/unit-quaternion-conjugation-is-onto-so-3.md)
- [Rodrigues' formula and exponential coordinates of rotations](../../../../Physics/classical-mechanics/robot-kinematics/rodrigues-formula-and-exponential-coordinates-of-rotations.md)

## Proof depends on

- [Spherical linear interpolation (slerp) of unit quaternions](spherical-linear-interpolation-of-unit-quaternions.md)
- [Unit quaternions represent rotations](../../../computational-geometry-and-graphics/computer-graphics-and-geometric-modeling/geometric-modeling-and-rendering/unit-quaternion-conjugation-is-onto-so-3.md)
- [Rodrigues' formula and exponential coordinates of rotations](../../../../Physics/classical-mechanics/robot-kinematics/rodrigues-formula-and-exponential-coordinates-of-rotations.md)
- [Great Circle Curve speed](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/geodesics-of-the-round-sphere/great-circle-curve-speed.md)

## Expansion

Proof prerequisites not yet separated into standalone pages: (i) for a unit pure quaternion $u$ and real $\beta$, conjugation $v \mapsto (\cos\beta + u\sin\beta) v (\cos\beta - u\sin\beta)$ on pure quaternions equals $\mathrm{Rot}(u, 2\beta)$ (linking the unit-quaternion homomorphism to Rodrigues' formula); (ii) the explicit homomorphism identity $R(pq) = R(p)R(q)$ from the linked unit-quaternion page.

## Sources

- K. Shoemake, "Animating rotation with quaternion curves", *Computer Graphics (Proceedings of SIGGRAPH '85)* 19(3):245–254, 1985, [doi:10.1145/325165.325242](https://doi.org/10.1145/325165.325242): Section 3.3 (p. 248), both forms of Slerp, $q_1 \cdot q_2 = \cos\theta$, and constant-speed great-arc interpolation; Section 3.4 (p. 248), opposite points represent the same rotation.
- L. Kavan, *Real-time Skeletal Animation*, Doctoral Thesis, Czech Technical University in Prague, 2007: Section 3.2, Equation (3.2) (p. 35, unit norm) and Lemma 3.1 (p. 36, constant rotation axis of Slerp); Section 4.2 (p. 50, constant speed and group form $p(p^* q)^t$ under $\langle p, q \rangle \ge 0$).
- K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*, Cambridge University Press, 2017: Section 3.2.3 (Rodrigues' formula for $\mathrm{Rot}(u, \alpha)$).
- E. B. Dam, M. Koch and M. Lillholm, "Quaternions, Interpolation and Animation", Technical Report DIKU-TR-98/5, Department of Computer Science, University of Copenhagen, 1998 (supplementary exposition): Section 6.1.5, Proposition 27 (p. 43), Proposition 28 (pp. 44–45), and Proposition 29 (pp. 45–46).
