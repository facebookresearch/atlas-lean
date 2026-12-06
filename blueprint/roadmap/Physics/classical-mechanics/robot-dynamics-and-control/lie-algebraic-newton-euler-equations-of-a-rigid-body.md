# Lie-algebraic Newton–Euler equations of a rigid body

In a center-of-mass body frame, the six-dimensional Newton–Euler equations of a rigid body take a single six-dimensional Lie-algebraic balance law coupling spatial inertia $\mathcal{G}_b$ with the co-adjoint Coriolis term.

Let a rigid body have constant spatial inertia $\mathcal{G}_b = \operatorname{blkdiag}(\mathcal{I}_b, m I_3) \succ 0$ in a center-of-mass body frame $\{b\}$, $C^1$ body twist $\mathcal{V}_b(t) = (\omega_b(t), v_b(t)) \in \mathbb{R}^6$, and net applied body wrench $\mathcal{F}_b = (m_b, f_b) \in \mathbb{R}^6$. Define the $6 \times 6$ twist Lie-bracket matrix

$$
[\mathrm{ad}_{\mathcal{V}_b}] = \begin{bmatrix} [\omega_b] & 0 \\ [v_b] & [\omega_b] \end{bmatrix}.
$$

The classical rotational and translational Newton–Euler laws

    $$
    m_b = \mathcal{I}_b \dot\omega_b + \omega_b \times (\mathcal{I}_b \omega_b), \qquad f_b = m(\dot v_b + \omega_b \times v_b)
    $$

    are equivalent to the single six-dimensional equation

    $$
    \mathcal{F}_b = \mathcal{G}_b \dot{\mathcal{V}}_b - [\mathrm{ad}_{\mathcal{V}_b}]^\top \mathcal{G}_b \mathcal{V}_b.
    $$

**Proof.** Expanding $-[\mathrm{ad}_{\mathcal{V}_b}]^\top \mathcal{G}_b \mathcal{V}_b$ with $[\omega_b]^\top = -[\omega_b]$ and $[v_b]^\top = -[v_b]$ gives upper block $\omega_b \times (\mathcal{I}_b\omega_b)$ (since $v_b \times v_b = 0$) and lower block $[\omega_b](m v_b) = m(\omega_b \times v_b)$, establishing the equivalence.

## Depends on

- [Spatial inertia matrix and rigid-body kinetic energy](spatial-inertia-matrix-and-rigid-body-kinetic-energy.md)
- [Rigid body motion, angular momentum, and Euler's equations](../rigid-bodies-and-mechanisms/rigid-body-motion-angular-momentum-and-euler-s-e/deriv-com-angular-momentum-eq-iff-euler.md)

## Proof depends on

- [Spatial inertia matrix and rigid-body kinetic energy](spatial-inertia-matrix-and-rigid-body-kinetic-energy.md)
- [Rigid body motion, angular momentum, and Euler's equations](../rigid-bodies-and-mechanisms/rigid-body-motion-angular-momentum-and-euler-s-e/deriv-com-angular-momentum-eq-iff-euler.md)

## Sources

- K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*, Cambridge University Press, 2017, [doi:10.1017/9781316661239](https://doi.org/10.1017/9781316661239), Section 8.2.2, Equation (8.40) (twist–wrench Newton–Euler equations).
- R. M. Murray, Z. Li, and S. S. Sastry, *A Mathematical Introduction to Robotic Manipulation*, CRC Press, 1994, [doi:10.1201/9781315136370](https://doi.org/10.1201/9781315136370), Chapter 4, Section 4.2.4, Newton–Euler equations for a rigid body, pp. 165–167.
