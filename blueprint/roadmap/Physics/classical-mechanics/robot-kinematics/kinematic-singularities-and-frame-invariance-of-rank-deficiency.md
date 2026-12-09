# Kinematic singularities and frame invariance of rank deficiency

A configuration $\theta \in \mathbb{R}^n$ of an open chain is kinematically singular in the space frame if and only if it is singular in the body frame, and for $n \ge 6$ the full six-dimensional Yoshikawa manipulability measure $w(\theta) = \sqrt{\det(JJ^\top)}$ is identical in both frames because $\det(\mathrm{Ad}_{T(\theta)}) = 1$.

Let $T(\theta) \in \mathrm{SE}(3)$ be the forward kinematics of an $n$-joint open chain with space Jacobian $J_s(\theta) \in \mathbb{R}^{6 \times n}$ and body Jacobian $J_b(\theta) \in \mathbb{R}^{6 \times n}$. Call $\theta$ a **kinematic singularity** if $\operatorname{rank} J_b(\theta) < \min(6, n)$. Then:

1. **Frame invariance of rank and singularities.** For every $\theta \in \mathbb{R}^n$, $\operatorname{rank} J_s(\theta) = \operatorname{rank} J_b(\theta)$ and $\ker J_s(\theta) = \ker J_b(\theta)$; hence $\theta$ is singular for $J_s$ if and only if it is singular for $J_b$.
2. **Loss of instantaneous velocity directions.** At a singular configuration with $n \ge 6$, $\operatorname{rank} J_b < 6$, so $(\operatorname{range} J_b)^\perp = \ker J_b^\top \ne \{0\}$: there exist nonzero end-effector twists not attainable by any finite joint velocity $\dot\theta \in \mathbb{R}^n$, and nonzero end-effector wrenches sustained with zero joint torque.
3. **Frame invariance of 6-DOF Yoshikawa measure.** For every $n \ge 6$ and every $\theta \in \mathbb{R}^n$,

    $$
    \det\big(J_s(\theta) J_s(\theta)^\top\big) = \det\big(J_b(\theta) J_b(\theta)^\top\big),
    $$

    so $w_s(\theta) = w_b(\theta)$, and $\theta$ is singular if and only if $w_b(\theta) = 0$. (By contrast, the individual singular values and condition number of $J_s$ and $J_b$ generally differ because $\mathrm{Ad}_{T(\theta)}$ is not orthogonal when $p(\theta) \ne 0$.)

**Proof.** Since $J_s(\theta) = \mathrm{Ad}_{T(\theta)} J_b(\theta)$ and $\mathrm{Ad}_{T(\theta)} \in \mathrm{GL}_6(\mathbb{R})$ is invertible, left multiplication by $\mathrm{Ad}_{T(\theta)}$ preserves matrix rank and null space, giving part 1. Part 2 follows immediately from $\dim \ker J_b^\top = 6 - \operatorname{rank} J_b > 0$ and statical duality. For part 3, $J_s J_s^\top = \mathrm{Ad}_T (J_b J_b^\top) \mathrm{Ad}_T^\top$; taking determinants of these $6 \times 6$ matrices and using $\det(\mathrm{Ad}_T) = 1$ gives

$$
\det(J_s J_s^\top) = (\det \mathrm{Ad}_T)^2 \det(J_b J_b^\top) = \det(J_b J_b^\top).
$$

Because $J_b J_b^\top$ is symmetric positive semidefinite of size $6 \times 6$, its determinant vanishes iff $\operatorname{rank}(J_b J_b^\top) = \operatorname{rank}(J_b) < 6$.

## Depends on

- [Body Jacobian and the space-body Jacobian relation](body-jacobian-and-space-body-relation.md)
- [Statical duality between manipulator Jacobians and joint torques](statical-duality-of-jacobian-and-joint-torques.md)
- [Yoshikawa manipulability ellipsoid and measure](yoshikawa-manipulability-ellipsoid-and-measure.md)

## Proof depends on

- [Adjoint representation of SE(3) and wrench transformation](adjoint-representation-and-wrench-transformation.md)
- [Body Jacobian and the space-body Jacobian relation](body-jacobian-and-space-body-relation.md)
- [Statical duality between manipulator Jacobians and joint torques](statical-duality-of-jacobian-and-joint-torques.md)
- [Yoshikawa manipulability ellipsoid and measure](yoshikawa-manipulability-ellipsoid-and-measure.md)

## Sources

- K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*, Cambridge University Press, 2017, [doi:10.1017/9781316661239](https://doi.org/10.1017/9781316661239), Section 5.3 (Singularity analysis, pp. 191–195) and Section 5.4 (Manipulability, pp. 196–199).
- R. M. Murray, Z. Li, and S. S. Sastry, *A Mathematical Introduction to Robotic Manipulation*, CRC Press, 1994, [doi:10.1201/9781315136370](https://doi.org/10.1201/9781315136370), Chapter 3, Section 3.4.3, Singularities, pp. 123–127.
