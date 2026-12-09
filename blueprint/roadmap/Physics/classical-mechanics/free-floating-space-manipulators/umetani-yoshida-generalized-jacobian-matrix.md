# Umetani–Yoshida Generalized Jacobian Matrix (GJM)

The Umetani–Yoshida Generalized Jacobian Matrix (GJM) is defined by $J^*(x_b, \theta) = J_m - J_b H_b^{-1} H_{bm} \in \mathbb{R}^{6 \times n}$, mapping joint rates $\dot\theta$ directly to inertial end-effector twists after eliminating base velocity via momentum conservation.

Consider a free-floating space manipulator with end-effector twist equation $v_e = J_b(x_b, \theta)\,\dot x_b + J_m(x_b, \theta)\,\dot\theta$ and conserved microgravity momentum relation $H_b(x_b, \theta)\,\dot x_b + H_{bm}(x_b, \theta)\,\dot\theta = \mathcal{P}(t)$, where $H_b(x_b, \theta) \succ 0$ is everywhere invertible.

Substituting $\dot x_b = -H_b^{-1} H_{bm}\,\dot\theta + H_b^{-1}\mathcal{P}$ into the end-effector twist equation yields

$$
v_e = J^*(x_b, \theta)\,\dot\theta + J_b(x_b, \theta)\,H_b(x_b, \theta)^{-1}\mathcal{P}(t),
$$

where the **Umetani–Yoshida Generalized Jacobian Matrix (GJM)** $J^*(x_b, \theta) \in \mathbb{R}^{6 \times n}$ is defined by

$$
J^*(x_b, \theta) = J_m(x_b, \theta) - J_b(x_b, \theta)\,H_b(x_b, \theta)^{-1}\,H_{bm}(x_b, \theta).
$$

Under zero initial system momentum ($\mathcal{P} \equiv 0$), the end-effector inertial velocity reduces to the exact linear differential kinematic map $v_e = J^*(x_b, \theta)\,\dot\theta$. In the limit of infinite base mass and inertia ($m_0 \to \infty$, $\lambda_{\min}(I_0) \to \infty$), $H_b^{-1} \to 0$ and the Generalized Jacobian Matrix converges pointwise to the classical fixed-base manipulator Jacobian $J_m$. Because $J^*$ incorporates $H_b^{-1} H_{bm}$, it depends on both the link mass–inertia parameters and the base orientation $R_0$, not merely on joint geometry.

## Depends on

- [Free-floating space manipulator kinematics and base–manipulator Jacobians](free-floating-space-manipulator-kinematics-and-jacobians.md)
- [Conservation of total linear and angular momentum for a free-floating space manipulator](conservation-of-linear-and-angular-momentum-in-microgravity.md)

## Proof depends on

- [Conservation of total linear and angular momentum for a free-floating space manipulator](conservation-of-linear-and-angular-momentum-in-microgravity.md)

## Sources

- Y. Umetani and K. Yoshida, *Resolved motion rate control of space manipulators with generalized Jacobian matrix*, IEEE Transactions on Robotics and Automation 5(3) (1989), 303–314, [doi:10.1109/70.34766](https://doi.org/10.1109/70.34766), Section II, Eqs. (12)–(16).
- B. Siciliano and O. Khatib (eds.), *Springer Handbook of Robotics*, 2nd edition, Springer, 2016, [doi:10.1007/978-3-319-32552-1](https://doi.org/10.1007/978-3-319-32552-1), Chapter 55 (Space Robotics, Section 55.2.2: Generalized Jacobian Matrix).
