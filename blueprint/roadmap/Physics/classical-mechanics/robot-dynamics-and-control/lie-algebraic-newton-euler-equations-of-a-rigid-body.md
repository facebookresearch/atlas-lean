# Lie-algebraic Newton–Euler equations of a rigid body

In any body-fixed frame, the six-dimensional Newton–Euler equations of a rigid body take a single six-dimensional Lie-algebraic balance law coupling spatial inertia $\mathcal{G}_b$ with the co-adjoint Coriolis term, preserving kinetic-energy power balance and covariance under constant frame changes.

Let a rigid body have constant spatial inertia $\mathcal{G}_b = \operatorname{blkdiag}(\mathcal{I}_b, m I_3) \succ 0$ in a center-of-mass body frame $\{b\}$, $C^1$ body twist $\mathcal{V}_b(t) = (\omega_b(t), v_b(t)) \in \mathbb{R}^6$, and net applied body wrench $\mathcal{F}_b = (m_b, f_b) \in \mathbb{R}^6$. Define the $6 \times 6$ twist Lie-bracket matrix

$$
[\mathrm{ad}_{\mathcal{V}_b}] = \begin{bmatrix} [\omega_b] & 0 \\ [v_b] & [\omega_b] \end{bmatrix}.
$$

1. **Compact Newton–Euler equation.** The classical rotational and translational Newton–Euler laws

    $$
    m_b = \mathcal{I}_b \dot\omega_b + \omega_b \times (\mathcal{I}_b \omega_b), \qquad f_b = m(\dot v_b + \omega_b \times v_b)
    $$

    are equivalent to the single six-dimensional equation

    $$
    \mathcal{F}_b = \mathcal{G}_b \dot{\mathcal{V}}_b - [\mathrm{ad}_{\mathcal{V}_b}]^\top \mathcal{G}_b \mathcal{V}_b.
    $$

2. **Kinetic-energy power balance.** Along every solution, the Coriolis–gyric term $-[\mathrm{ad}_{\mathcal{V}_b}]^\top \mathcal{G}_b \mathcal{V}_b$ does zero work, so

    $$
    \frac{d}{dt}\left(\frac{1}{2}\mathcal{V}_b^\top \mathcal{G}_b \mathcal{V}_b\right) = \mathcal{V}_b^\top \mathcal{F}_b.
    $$

3. **Frame covariance.** In any other body-fixed frame $\{a\}$ with constant transform $T_{ba} \in \mathrm{SE}(3)$, $\mathcal{V}_b = \mathrm{Ad}_{T_{ba}}\mathcal{V}_a$, $\mathcal{F}_a = \mathrm{Ad}_{T_{ba}}^\top \mathcal{F}_b$, and transformed inertia $\mathcal{G}_a$ (by congruence via $\mathrm{Ad}_{T_{ba}}$), the equation keeps the identical form

    $$
    \mathcal{F}_a = \mathcal{G}_a \dot{\mathcal{V}}_a - [\mathrm{ad}_{\mathcal{V}_a}]^\top \mathcal{G}_a \mathcal{V}_a.
    $$

**Proof.** Expanding $-[\mathrm{ad}_{\mathcal{V}_b}]^\top \mathcal{G}_b \mathcal{V}_b$ with $[\omega_b]^\top = -[\omega_b]$ and $[v_b]^\top = -[v_b]$ gives upper block $\omega_b \times (\mathcal{I}_b\omega_b)$ (since $v_b \times v_b = 0$) and lower block $[\omega_b](m v_b) = m(\omega_b \times v_b)$, establishing part 1. For part 2, $[\mathrm{ad}_{\mathcal{V}_b}]\mathcal{V}_b = 0$ by antisymmetry of the cross product, so $\mathcal{V}_b^\top [\mathrm{ad}_{\mathcal{V}_b}]^\top = 0$; pairing part 1 with $\mathcal{V}_b^\top$ gives

$$
\mathcal{V}_b^\top \mathcal{F}_b = \mathcal{V}_b^\top \mathcal{G}_b \dot{\mathcal{V}}_b = \frac{d}{dt}\left(\frac{1}{2}\mathcal{V}_b^\top \mathcal{G}_b \mathcal{V}_b\right).
$$

For part 3, conjugation equivariance of the $\mathfrak{se}(3)$ Lie bracket gives

$$
\mathrm{Ad}_{T_{ba}} [\mathrm{ad}_{\mathcal{V}_a}] = [\mathrm{ad}_{\mathcal{V}_b}] \mathrm{Ad}_{T_{ba}},
$$

so left-multiplying part 1 by $\mathrm{Ad}_{T_{ba}}^\top$ and substituting $\mathcal{V}_b = \mathrm{Ad}_{T_{ba}}\mathcal{V}_a$ yields part 3.

## Depends on

- [Spatial inertia matrix and rigid-body kinetic energy](spatial-inertia-matrix-and-rigid-body-kinetic-energy.md)
- [Rigid body motion, angular momentum, and Euler's equations](../rigid-bodies-and-mechanisms/rigid-body-motion-angular-momentum-and-euler-s-e/deriv-com-angular-momentum-eq-iff-euler.md)

## Proof depends on

- [Spatial inertia matrix and rigid-body kinetic energy](spatial-inertia-matrix-and-rigid-body-kinetic-energy.md)
- [Rigid body motion, angular momentum, and Euler's equations](../rigid-bodies-and-mechanisms/rigid-body-motion-angular-momentum-and-euler-s-e/deriv-com-angular-momentum-eq-iff-euler.md)

## Sources

- K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*, Cambridge University Press, 2017, [doi:10.1017/9781316661239](https://doi.org/10.1017/9781316661239), Sections 8.2.2–8.2.3 (twist–wrench Newton–Euler equations).
- R. M. Murray, Z. Li, and S. S. Sastry, *A Mathematical Introduction to Robotic Manipulation*, CRC Press, 1994, [doi:10.1201/9781315136370](https://doi.org/10.1201/9781315136370), Chapter 4, Section 4.2.4, Newton–Euler equations for a rigid body, pp. 165–167.
- R. Featherstone, *Rigid Body Dynamics Algorithms*, Springer, 2008, [doi:10.1007/978-1-4899-7560-7](https://doi.org/10.1007/978-1-4899-7560-7), spatial equation of motion of a rigid body.
