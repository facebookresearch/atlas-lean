# Boundary and folded singularities of the planar two-link revolute arm

When the non-singularity hypothesis $\sin\theta_2 \ne 0$ fails at $\theta_2 \equiv 0$ ($\|p\|_2 = 2$) or $\theta_2 \equiv \pi$ ($\|p\|_2 = 0$), the planar 2R Jacobian drops to rank $1$, instantaneous radial velocity is unattainable, $J^{-1}$ blows up, and damped least-squares control restores bounded joint velocities.

Let $J(\theta_1, \theta_2) \in \mathbb{R}^{2 \times 2}$ be the Jacobian of the unit-link planar 2R arm ($L_1 = L_2 = 1$), and define the unit radial vector $u_{\mathrm{rad}}(\theta_1) = (\cos\theta_1, \sin\theta_1)^\top$ and tangential vector $u_{\mathrm{tan}}(\theta_1) = (-\sin\theta_1, \cos\theta_1)^\top$.

1. **Exact singularity locus.** $\det J(\theta_1, \theta_2) = 0$ if and only if $\theta_2 \equiv 0 \pmod{2\pi}$ (outer boundary $\|p\|_2 = 2$) or $\theta_2 \equiv \pi \pmod{2\pi}$ (folded origin $\|p\|_2 = 0$). At every singular configuration, $\operatorname{rank} J(\theta_1, \theta_2) = 1$.
2. **Unattainable radial velocity and null space.** At both $\theta_2 = 0$ and $\theta_2 = \pi$,

    $$
    u_{\mathrm{rad}}(\theta_1)^\top J(\theta_1, \theta_2) = (0, 0), \qquad \operatorname{range} J(\theta_1, \theta_2) = \operatorname{span}\{u_{\mathrm{tan}}(\theta_1)\},
    $$

    so no finite joint velocity $\dot\theta \in \mathbb{R}^2$ produces a nonzero radial end-effector velocity $v$ with $u_{\mathrm{rad}}(\theta_1)^\top v \ne 0$. The null space is $\ker J(\theta_1, 0) = \operatorname{span}\{(-1, 2)^\top\}$ (nonzero singular value $\sqrt{5}$) and $\ker J(\theta_1, \pi) = \operatorname{span}\{(1, 0)^\top\}$ (nonzero singular value $1$, spinning link 1 while the tip stays at the origin).

3. **Failure of exact inversion and damped least-squares regularization.** Whenever $\sin\theta_2 \ne 0$, $J(\theta_1, \theta_2)$ is invertible, and $\|J(\theta_1, \theta_2)^{-1}\|_2 \to \infty$ as $\sin\theta_2 \to 0$. For any damping $\lambda > 0$, the damped least-squares operator $J_\lambda^+ = J^\top (J J^\top + \lambda^2 I_2)^{-1}$ remains smooth and bounded everywhere with $\|J_\lambda^+\|_2 \le 1/(2\lambda)$. At the singular configurations $\theta_2 \in \{0, \pi\}$, $J_\lambda^+$ annihilates the unattainable radial direction ($J_\lambda^+ u_{\mathrm{rad}}(\theta_1) = 0$).

**Proof.** Direct substitution gives

$$
J(\theta_1, 0) = u_{\mathrm{tan}}(\theta_1)\begin{bmatrix} 2 & 1 \end{bmatrix}, \qquad J(\theta_1, \pi) = -u_{\mathrm{tan}}(\theta_1)\begin{bmatrix} 0 & 1 \end{bmatrix}.
$$

Both matrices have rank $1$, column space spanned by $u_{\mathrm{tan}}(\theta_1)$ (equal to $u_{\mathrm{rad}}(\theta_1)^\perp$), and the stated null spaces and singular values $\|(2, 1)\|_2 = \sqrt{5}$ and $\|(0, -1)\|_2 = 1$. For part 3, $\sigma_1\sigma_2 = |\det J| = |\sin\theta_2|$ while $\sigma_1 \ge \|J_{:2}\|_2 = 1$, so $\|J^{-1}\|_2 = \sigma_2^{-1} = \sigma_1/|\sin\theta_2| \ge 1/|\sin\theta_2|$. The damped least-squares behavior at $\theta_2 \in \{0, \pi\}$ follows directly from the rank-$1$ singular value decompositions of $J(\theta_1, 0)$ and $J(\theta_1, \pi)$ together with the general damped least-squares bound.

## Depends on

- [Jacobian determinant and manipulability of the planar two-link revolute arm](planar-two-link-revolute-arm-jacobian-determinant-and-manipulability.md)
- [Kinematic singularities and frame invariance of rank deficiency](kinematic-singularities-and-frame-invariance-of-rank-deficiency.md)
- [Damped least-squares inverse kinematics near singularities](damped-least-squares-inverse-kinematics-near-singularities.md)

## Proof depends on

- [Jacobian determinant and manipulability of the planar two-link revolute arm](planar-two-link-revolute-arm-jacobian-determinant-and-manipulability.md)
- [Kinematic singularities and frame invariance of rank deficiency](kinematic-singularities-and-frame-invariance-of-rank-deficiency.md)
- [Damped least-squares inverse kinematics near singularities](damped-least-squares-inverse-kinematics-near-singularities.md)

## Expansion

Derived here, not stated in the sources:

- Since $\sigma_1^2 + \sigma_2^2 = \operatorname{tr}(J J^\top) = 3 + 2\cos\theta_2$ and $\sigma_1 \sigma_2 = |\sin\theta_2|$, $\sigma_1 \ge \sqrt{(3 + 2\cos\theta_2)/2}$, hence $\|J^{-1}\|_2 = \sigma_1/|\sin\theta_2| \ge \sqrt{(3 + 2\cos\theta_2)/2}/|\sin\theta_2|$.
- At the singular configurations, $J_\lambda^+$ maps $u_{\mathrm{tan}}(\theta_1)$ to a joint velocity of Euclidean norm $\sqrt{5}/(5 + \lambda^2)$ at $\theta_2 = 0$ and $1/(1 + \lambda^2)$ at $\theta_2 = \pi$, by the rank-$1$ singular value decompositions with nonzero singular values $\sqrt{5}$ and $1$.

## Sources

- K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*, Cambridge University Press, 2017, [doi:10.1017/9781316661239](https://doi.org/10.1017/9781316661239), Section 5.3, Singularity analysis of a planar arm, pp. 191–195.
- C. W. Wampler, *Manipulator Inverse Kinematic Solutions Based on Vector Formulations and Damped Least-Squares Methods*, IEEE Transactions on Systems, Man, and Cybernetics 16(1) (1986), 93–101, [doi:10.1109/TSMC.1986.289285](https://doi.org/10.1109/TSMC.1986.289285), Sections II–III, Damped least-squares inverse kinematics near singularities, pp. 94–99.
- Y. Nakamura and H. Hanafusa, *Inverse Kinematic Solutions With Singularity Robustness for Robot Manipulator Control*, Journal of Dynamic Systems, Measurement, and Control 108(3) (1986), 163–171, [doi:10.1115/1.3143764](https://doi.org/10.1115/1.3143764), Section 2, Singularity-robust inverse, pp. 164–167.
- B. Siciliano, L. Sciavicco, L. Villani, and G. Oriolo, *Robotics: Modelling, Planning and Control*, Springer, 2009, [doi:10.1007/978-1-84628-642-1](https://doi.org/10.1007/978-1-84628-642-1), Chapter 3 (Differential Kinematics and Statics), Kinematic singularities and damped least-squares inverse.
