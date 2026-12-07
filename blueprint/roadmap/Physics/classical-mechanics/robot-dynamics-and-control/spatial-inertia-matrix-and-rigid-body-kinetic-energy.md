# Spatial inertia matrix and rigid-body kinetic energy

For a rigid body of mass $m > 0$ and symmetric positive-definite center-of-mass inertia tensor $\mathcal{I}_b \in \mathbb{R}^{3 \times 3}$, the $6 \times 6$ spatial inertia matrix $\mathcal{G}_b = \operatorname{blkdiag}(\mathcal{I}_b, m I_3)$ is symmetric positive definite, and represents kinetic energy as $\frac{1}{2}\mathcal{V}_b^\top \mathcal{G}_b \mathcal{V}_b$.

Let a rigid body have total mass $m > 0$ and symmetric positive-definite rotational inertia tensor $\mathcal{I}_b \in \mathbb{R}^{3 \times 3}$ expressed in a body frame $\{b\}$ whose origin is the center of mass. Define its $6 \times 6$ **spatial inertia matrix** in $\{b\}$ by

$$
\mathcal{G}_b = \begin{bmatrix} \mathcal{I}_b & 0 \\ 0 & m I_3 \end{bmatrix} \in \mathbb{R}^{6 \times 6},
$$

and for any body twist $\mathcal{V}_b = (\omega_b, v_b) \in \mathbb{R}^6$, define its **spatial momentum** $\mathcal{P}_b = \mathcal{G}_b \mathcal{V}_b$.

$\mathcal{G}_b$ is symmetric positive definite, and the total kinetic energy of the rigid body is

$$
K = \frac{1}{2}\omega_b^\top \mathcal{I}_b \omega_b + \frac{1}{2} m \|v_b\|_2^2 = \frac{1}{2}\mathcal{V}_b^\top \mathcal{G}_b \mathcal{V}_b.
$$

**Proof.** This is immediate because $\mathcal{I}_b \succ 0$ and $m I_3 \succ 0$ give a block-diagonal symmetric positive-definite matrix.

## Expansion

Statement prerequisites:

- [Homogeneous transformation matrices represent rigid motions](../robot-kinematics/homogeneous-transformation-matrices-represent-rigid-motions.md)
- [Rigid body motion, angular momentum, and Euler's equations](../rigid-bodies-and-mechanisms/rigid-body-motion-angular-momentum-and-euler-s-e/deriv-com-angular-momentum-eq-iff-euler.md)

Proof prerequisites:

- [Homogeneous transformation matrices represent rigid motions](../robot-kinematics/homogeneous-transformation-matrices-represent-rigid-motions.md)
- [Rigid body motion, angular momentum, and Euler's equations](../rigid-bodies-and-mechanisms/rigid-body-motion-angular-momentum-and-euler-s-e/deriv-com-angular-momentum-eq-iff-euler.md)

## Sources

- K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*, Cambridge University Press, 2017, [doi:10.1017/9781316661239](https://doi.org/10.1017/9781316661239), Section 8.2.2, Equations (8.32)–(8.33) (spatial inertia matrix and kinetic energy).
- R. M. Murray, Z. Li, and S. S. Sastry, *A Mathematical Introduction to Robotic Manipulation*, CRC Press, 1994, [doi:10.1201/9781315136370](https://doi.org/10.1201/9781315136370), Chapter 4, Section 4.2.2, Inertial properties of rigid bodies, pp. 160–164.
