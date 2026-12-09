# Resolved-motion-rate control via the Generalized Jacobian Matrix

Away from dynamic singularities ($\operatorname{rank} J^* = 6$), the Generalized Jacobian resolved-motion-rate law $\dot\theta = (J^*)^+(v_{e,d} - J_b H_b^{-1}\mathcal{P}) + (I_n - (J^*)^+ J^*)\zeta$ tracks arbitrary inertial end-effector twists exactly, whereas naive fixed-base inverse kinematics incurs an exact base-reaction drift error.

Consider a free-floating space manipulator with $n \ge 6$ joints, conserved system momentum $\mathcal{P}(t)$, end-effector twist relation $v_e = J^*(x_b, \theta)\,\dot\theta + J_b H_b^{-1}\mathcal{P}(t)$, and desired inertial end-effector twist $v_{e,d} \in \mathbb{R}^6$.

**Theorem (GJM resolved-motion-rate tracking and fixed-base error quantification).**
1. **Exact tracking via GJM.** At every configuration $(x_b, \theta)$ that is not dynamically singular ($\operatorname{rank} J^*(x_b, \theta) = 6$), the right Moore–Penrose pseudoinverse $(J^*)^+ = (J^*)^\top \bigl(J^*(J^*)^\top\bigr)^{-1}$ exists and the resolved-motion-rate control law

$$
\dot\theta = (J^*)^+ \bigl(v_{e,d} - J_b H_b^{-1}\mathcal{P}\bigr) + \bigl(I_n - (J^*)^+ J^*\bigr)\zeta \qquad (\zeta \in \mathbb{R}^n)
$$

achieves exact inertial end-effector tracking $v_e = v_{e,d}$ for every free null-space vector $\zeta \in \mathbb{R}^n$ (which for $n > 6$ can simultaneously minimize base-attitude disturbance or avoid dynamic singularities).
2. **Exact velocity error of naive fixed-base control.** If $\mathcal{P} = 0$ and a controller instead applies the fixed-base inverse-kinematics law $\dot\theta_{\mathrm{fixed}} = J_m^+ v_{e,d}$ (assuming $\operatorname{rank} J_m = 6$), the resulting inertial end-effector twist error is exactly

$$
v_e - v_{e,d} = -J_b(x_b, \theta)\,H_b(x_b, \theta)^{-1}\,H_{bm}(x_b, \theta)\,J_m(x_b, \theta)^+ v_{e,d},
$$

which is nonzero whenever the joint motion $J_m^+ v_{e,d}$ excites base momentum ($H_{bm} J_m^+ v_{e,d} \neq 0$).

**Proof.** When $\operatorname{rank} J^* = 6$, $J^* (J^*)^\top \in \mathbb{R}^{6\times 6}$ is symmetric positive definite and invertible, so $J^*(J^*)^+ = I_6$ and $J^*(I_n - (J^*)^+ J^*) = 0$. Substituting the GJM control law into $v_e = J^*\dot\theta + J_b H_b^{-1}\mathcal{P}$ yields $v_e = (v_{e,d} - J_b H_b^{-1}\mathcal{P}) + 0 + J_b H_b^{-1}\mathcal{P} = v_{e,d}$. For part 2, substituting $\dot\theta_{\mathrm{fixed}} = J_m^+ v_{e,d}$ into $v_e = (J_m - J_b H_b^{-1} H_{bm})\dot\theta_{\mathrm{fixed}}$ with $J_m J_m^+ = I_6$ gives $v_e = v_{e,d} - J_b H_b^{-1} H_{bm} J_m^+ v_{e,d}$, proving the exact error formula (and since $J_b H_b^{-1}$ is invertible, the error vanishes if and only if $H_{bm} J_m^+ v_{e,d} = 0$).

## Depends on

- [Umetani–Yoshida Generalized Jacobian Matrix (GJM)](umetani-yoshida-generalized-jacobian-matrix.md)
- [Dynamic singularities versus kinematic singularities of free-floating space manipulators](dynamic-singularities-versus-kinematic-singularities.md)

## Proof depends on

- [Umetani–Yoshida Generalized Jacobian Matrix (GJM)](umetani-yoshida-generalized-jacobian-matrix.md)

## Sources

- Y. Umetani and K. Yoshida, *Resolved motion rate control of space manipulators with generalized Jacobian matrix*, IEEE Transactions on Robotics and Automation 5(3) (1989), 303–314, [doi:10.1109/70.34766](https://doi.org/10.1109/70.34766), Section III (Resolved motion rate control via GJM).
- M. Wilde, S. Kwok Choon, A. Grompone, and M. Romano, *Equations of motion of free-floating spacecraft-manipulator systems: an engineer's tutorial*, Frontiers in Robotics and AI 5 (2018), Article 41, [doi:10.3389/frobt.2018.00041](https://doi.org/10.3389/frobt.2018.00041), Section 3.
