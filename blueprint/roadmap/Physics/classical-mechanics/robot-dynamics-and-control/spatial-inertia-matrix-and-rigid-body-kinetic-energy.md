# Spatial inertia matrix and rigid-body kinetic energy

For a rigid body of mass $m > 0$ and symmetric positive-definite center-of-mass inertia tensor $\mathcal{I}_b \in \mathbb{R}^{3 \times 3}$, the $6 \times 6$ spatial inertia matrix $\mathcal{G}_b = \operatorname{blkdiag}(\mathcal{I}_b, m I_3)$ is symmetric positive definite, represents kinetic energy as $\frac{1}{2}\mathcal{V}_b^\top \mathcal{G}_b \mathcal{V}_b$, and transforms by congruence under frame changes.

Let a rigid body have total mass $m > 0$ and symmetric positive-definite rotational inertia tensor $\mathcal{I}_b \in \mathbb{R}^{3 \times 3}$ expressed in a body frame $\{b\}$ whose origin is the center of mass. Define its $6 \times 6$ **spatial inertia matrix** in $\{b\}$ by

$$
\mathcal{G}_b = \begin{bmatrix} \mathcal{I}_b & 0 \\ 0 & m I_3 \end{bmatrix} \in \mathbb{R}^{6 \times 6},
$$

and for any body twist $\mathcal{V}_b = (\omega_b, v_b) \in \mathbb{R}^6$, define its **spatial momentum** $\mathcal{P}_b = \mathcal{G}_b \mathcal{V}_b$.

1. **Positive definiteness and kinetic energy.** $\mathcal{G}_b$ is symmetric positive definite, and the total kinetic energy of the rigid body is

    $$
    K = \frac{1}{2}\omega_b^\top \mathcal{I}_b \omega_b + \frac{1}{2} m \|v_b\|_2^2 = \frac{1}{2}\mathcal{V}_b^\top \mathcal{G}_b \mathcal{V}_b.
    $$

2. **Congruence frame transformation.** For any other body-fixed frame $\{a\}$ related to $\{b\}$ by a constant rigid transform $T_{ba} = (R_{ba}, p_{ba}) \in \mathrm{SE}(3)$ (so $\mathcal{V}_b = \mathrm{Ad}_{T_{ba}}\mathcal{V}_a$), the spatial inertia matrix expressed in $\{a\}$ is

    $$
    \mathcal{G}_a = \mathrm{Ad}_{T_{ba}}^\top \mathcal{G}_b \mathrm{Ad}_{T_{ba}} \succ 0,
    $$

    preserving kinetic energy $K = \frac{1}{2}\mathcal{V}_a^\top \mathcal{G}_a \mathcal{V}_a$.

3. **Parallel-axis block form.** When $\{a\}$ has the same orientation as $\{b\}$ ($R_{ba} = I_3$) and origin offset $c = p_{ab} = -p_{ba}$ (the center of mass coordinates in $\{a\}$), $\mathcal{G}_a$ expands to

    $$
    \mathcal{G}_a = \begin{bmatrix} \mathcal{I}_b - m[c]^2 & m[c] \\ -m[c] & m I_3 \end{bmatrix},
    $$

    where $-m[c]^2 = m(\|c\|_2^2 I_3 - c c^\top)$ is the classical Steiner parallel-axis shift.

**Proof.** Part 1 is immediate because $\mathcal{I}_b \succ 0$ and $m I_3 \succ 0$ give a block-diagonal symmetric positive-definite matrix. For part 2, substituting $\mathcal{V}_b = \mathrm{Ad}_{T_{ba}}\mathcal{V}_a$ into $\frac{1}{2}\mathcal{V}_b^\top \mathcal{G}_b \mathcal{V}_b$ yields

$$
K = \frac{1}{2}\mathcal{V}_a^\top \big(\mathrm{Ad}_{T_{ba}}^\top \mathcal{G}_b \mathrm{Ad}_{T_{ba}}\big)\mathcal{V}_a,
$$

and invertibility of $\mathrm{Ad}_{T_{ba}}$ preserves positive definiteness. For part 3, substituting $R_{ba} = I_3$ and $p_{ba} = -c$ into $\mathrm{Ad}_{T_{ba}}$ gives $\begin{bmatrix} I_3 & 0 \\ -[c] & I_3 \end{bmatrix}$; multiplying out $\mathrm{Ad}_{T_{ba}}^\top \mathcal{G}_b \mathrm{Ad}_{T_{ba}}$ with $[c]^\top = -[c]$ yields the displayed parallel-axis block matrix.

## Depends on

- [Homogeneous transformation matrices represent rigid motions](../robot-kinematics/homogeneous-transformation-matrices-represent-rigid-motions.md)
- [Rigid body motion, angular momentum, and Euler's equations](../rigid-bodies-and-mechanisms/rigid-body-motion-angular-momentum-and-euler-s-e/deriv-com-angular-momentum-eq-iff-euler.md)

## Proof depends on

- [Homogeneous transformation matrices represent rigid motions](../robot-kinematics/homogeneous-transformation-matrices-represent-rigid-motions.md)
- [Rigid body motion, angular momentum, and Euler's equations](../rigid-bodies-and-mechanisms/rigid-body-motion-angular-momentum-and-euler-s-e/deriv-com-angular-momentum-eq-iff-euler.md)

## Sources

- K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*, Cambridge University Press, 2017, [doi:10.1017/9781316661239](https://doi.org/10.1017/9781316661239), Sections 8.2.2–8.2.3 (spatial inertia and frame transformations).
- R. M. Murray, Z. Li, and S. S. Sastry, *A Mathematical Introduction to Robotic Manipulation*, CRC Press, 1994, [doi:10.1201/9781315136370](https://doi.org/10.1201/9781315136370), Chapter 4, Section 4.2.2, Inertial properties of rigid bodies, pp. 160–164.
- R. Featherstone, *Rigid Body Dynamics Algorithms*, Springer, 2008, [doi:10.1007/978-1-4899-7560-7](https://doi.org/10.1007/978-1-4899-7560-7), spatial inertia and coordinate transformations.
