# Holonomic center-of-mass conservation and barycentric reduction of a space manipulator

Linear momentum conservation $P = M_{\mathrm{tot}} \dot r_g = P_0$ integrates explicitly to $r_g(t) = r_g(0) + (P_0/M_{\mathrm{tot}}) t$, eliminating base translation holonomically and reducing the zero-momentum free-floating dynamics to the rotational–joint configuration space $\mathrm{SO}(3) \times \mathcal{Q}_m$.

Consider a free-floating space manipulator of total mass $M_{\mathrm{tot}} = \sum_{i=0}^n m_i > 0$ with zero external forces ($P(t) \equiv P_0$) and system center of mass $r_g(t) = M_{\mathrm{tot}}^{-1} \sum_{i=0}^n m_i r_i(t)$.

**Theorem (Holonomic translational elimination and barycentric reduction).**
1. **Integrability of linear momentum.** The three linear-momentum equations $M_{\mathrm{tot}}\dot r_g = P_0$ are holonomic: for all $t \in \mathbb{R}$,

$$
r_g(t) = r_g(0) + \frac{P_0}{M_{\mathrm{tot}}}\,t.
$$

In the center-of-mass inertial frame where $P_0 = 0$ and $r_g(0) = 0$, the base center-of-mass position $r_0$ is an exact smooth algebraic function of base attitude $R_0 \in \mathrm{SO}(3)$ and joint configuration $\theta \in \mathcal{Q}_m$ alone:

$$
r_0(R_0, \theta) = -R_0\, r_{g/0}^{(0)}(\theta), \qquad r_{g/0}^{(0)}(\theta) = \frac{1}{M_{\mathrm{tot}}}\sum_{i=1}^n m_i\, p_{i/0}^{(0)}(\theta),
$$

where $p_{i/0}^{(0)}(\theta)$ is the position of link $i$'s center of mass relative to the base center of mass resolved in the base body frame.
2. **Reduced rotational momentum constraint.** In the zero-linear-momentum frame ($P_0 = 0$), eliminating $v_0 = -M_{\mathrm{tot}}^{-1} J_{Tw}\dot\theta + (r_g - r_0)\times\omega_0$ from the angular-momentum equation yields the reduced **centroidal angular-momentum constraint** on $\mathrm{SO}(3) \times \mathcal{Q}_m$:

$$
\tilde H_\omega(\theta)\,\omega_0^{(0)} + \tilde H_{\omega m}(\theta)\,\dot\theta = R_0^\top L_O,
$$

where the body-frame locked centroidal inertia matrix

$$
\tilde H_\omega(\theta) = H_\omega^{(0)}(\theta) + M_{\mathrm{tot}}\bigl[r_{g/0}^{(0)}(\theta)\bigr]_\times^2 \succ 0
$$

is symmetric positive definite (the Schur complement of $M_{\mathrm{tot}} I_3$ in $H_b^{(0)}$), and $\tilde H_{\omega m}(\theta) = H_{\omega m}^{(0)}(\theta) - [r_{g/0}^{(0)}(\theta)]_\times J_{Tw}^{(0)}(\theta) \in \mathbb{R}^{3 \times n}$ depends solely on the joint configuration $\theta$ (independent of $R_0$).

**Proof.** Integrating $\dot r_g = P_0 / M_{\mathrm{tot}}$ yields $r_g(t) = r_g(0) + (P_0 / M_{\mathrm{tot}}) t$. In the zero-momentum frame ($r_g \equiv 0$), writing $r_i = r_0 + R_0 p_{i/0}^{(0)}(\theta)$ gives $0 = M_{\mathrm{tot}} r_0 + R_0 \sum_{i=1}^n m_i p_{i/0}^{(0)}(\theta)$, solving uniquely for $r_0 = -R_0 r_{g/0}^{(0)}(\theta)$. Applying block Gaussian elimination to the $6 \times 6$ system $H_b^{(0)} (v_0^{(0)}; \omega_0^{(0)}) + H_{bm}^{(0)} \dot\theta = (0;\, R_0^\top L_O)$ using $H_{b,11}^{(0)} = M_{\mathrm{tot}} I_3$ and $H_{b,12}^{(0)} = -M_{\mathrm{tot}}[r_{g/0}^{(0)}]_\times$ eliminates $v_0^{(0)}$ and produces the Schur complement $\tilde H_\omega = H_\omega^{(0)} - (M_{\mathrm{tot}}[r_{g/0}^{(0)}]_\times)(M_{\mathrm{tot}} I_3)^{-1}(-M_{\mathrm{tot}}[r_{g/0}^{(0)}]_\times) = H_\omega^{(0)} + M_{\mathrm{tot}}[r_{g/0}^{(0)}]_\times^2 \succ 0$ (which is positive definite since $H_b^{(0)} \succ 0$) and the reduced coupling matrix $\tilde H_{\omega m}(\theta)$.

## Depends on

- [Partitioned block inertia matrix and microgravity Lagrangian of a space manipulator](partitioned-block-inertia-matrix-of-a-space-manipulator.md)
- [Conservation of total linear and angular momentum for a free-floating space manipulator](conservation-of-linear-and-angular-momentum-in-microgravity.md)

## Proof depends on

- [Partitioned block inertia matrix and microgravity Lagrangian of a space manipulator](partitioned-block-inertia-matrix-of-a-space-manipulator.md)
- [Conservation of total linear and angular momentum for a free-floating space manipulator](conservation-of-linear-and-angular-momentum-in-microgravity.md)

## Sources

- E. Papadopoulos and S. Dubowsky, *On the nature of control algorithms for free-floating space manipulators*, IEEE Transactions on Robotics and Automation 7(6) (1991), 750–758, [doi:10.1109/70.105384](https://doi.org/10.1109/70.105384), Section II (Barycentric vectors and CoM reduction).
- Y. Nakamura and R. Mukherjee, *Nonholonomic path planning of space robots via a bidirectional approach*, IEEE Transactions on Robotics and Automation 7(4) (1991), 500–514, [doi:10.1109/70.86080](https://doi.org/10.1109/70.86080), Section II.
