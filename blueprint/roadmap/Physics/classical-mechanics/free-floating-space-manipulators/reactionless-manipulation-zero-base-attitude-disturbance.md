# Reactionless manipulation theorem: zero base-attitude disturbance via the reaction null-space

Starting from rest ($\omega_0(0) = 0$, $\dot\theta(0) = 0$), any joint trajectory satisfying $\dot\theta(t) = P_{\mathrm{RNS}}(\theta(t))\,\zeta(t)$ maintains identically zero base angular velocity $\omega_0(t) \equiv 0$ and constant attitude $R_0(t) \equiv R_0(0)$, achieving decoupled task motion whenever $\operatorname{rank}(J_m P_{\mathrm{RNS}})$ covers the task subspace.

Consider a free-floating space manipulator with $n \ge 4$ joints in microgravity with zero initial total linear and angular momentum ($P_0 = 0$, $L_O = 0$, e.g., starting from rest with $\omega_0(0) = 0$, $\dot\theta(0) = 0$). Let $P_{\mathrm{RNS}}(\theta) = I_n - \tilde H_{\omega m}(\theta)^+\tilde H_{\omega m}(\theta)$ be the reaction null-space projector. For a $k$-dimensional end-effector task ($1 \le k \le n - 3$, e.g., 3D inertial end-effector positioning with $k = 3$ for an $n \ge 6$ arm), let $J_{\mathrm{task}}(\theta) \in \mathbb{R}^{k \times n}$ denote the effective inertial task Jacobian under zero base rotation ($\omega_0 \equiv 0$) and holonomic center-of-mass translation ($v_0 = -M_{\mathrm{tot}}^{-1} J_{Tw}(\theta)\dot\theta$), namely $J_{\mathrm{task}}(\theta) = J_{m,\mathrm{task}}(\theta) - J_{b,v,\mathrm{task}}(\theta)\,M_{\mathrm{tot}}^{-1} J_{Tw}(\theta)$.

**Theorem (Yoshida–Nenchev zero-reaction manipulation).**
1. **Exact zero attitude disturbance.** If a $C^1$ joint trajectory $\theta : [0, T] \to \mathcal{Q}_m$ satisfies $\dot\theta(t) \in \mathcal{N}_{\mathrm{RNS}}(\theta(t))$ (equivalently $\dot\theta(t) = P_{\mathrm{RNS}}(\theta(t))\,\zeta(t)$ for some $\zeta(t) \in \mathbb{R}^n$) for all $t \in [0, T]$, then

$$
\omega_0(t) \equiv 0 \qquad \text{and} \qquad R_0(t) \equiv R_0(0) \qquad \forall t \in [0, T],
$$

requiring zero attitude-control thruster propellant or reaction-wheel torque to hold the spacecraft pointing fixed.
2. **Simultaneous reactionless task tracking.** When $\operatorname{rank}\bigl(J_{\mathrm{task}}(\theta) P_{\mathrm{RNS}}(\theta)\bigr) = k$ (requiring at least $n \ge k + 3$ joints when $\operatorname{rank}\tilde H_{\omega m}(\theta) = 3$), choosing the minimum-norm reactionless joint velocity

$$
\dot\theta = P_{\mathrm{RNS}}(\theta)\bigl(J_{\mathrm{task}}(\theta) P_{\mathrm{RNS}}(\theta)\bigr)^+ \dot x_{\mathrm{task},d}
$$

achieves exact inertial end-effector task tracking $J_{\mathrm{task}}(\theta)\dot\theta = \dot x_{\mathrm{task},d}$ with identically zero base angular velocity $\omega_0 \equiv 0$.
3. **Acceleration-level realization.** Differentiating $\tilde H_{\omega m}(\theta)\dot\theta = 0$ shows that along a reactionless path, the joint accelerations obey $\tilde H_{\omega m}(\theta)\ddot\theta + \dot{\tilde H}_{\omega m}(\theta, \dot\theta)\dot\theta = 0$, which is realized by internal joint torques $\tau = H^*(\theta)\ddot\theta + C^*(\theta, \dot\theta)\dot\theta$ with zero net angular reaction torque on the base.

**Proof.** From barycentric reduction under $P_0 = 0, L_O = 0$, $\tilde H_\omega(\theta)\omega_0^{(0)}(t) = -\tilde H_{\omega m}(\theta(t))\dot\theta(t)$. Since $P_{\mathrm{RNS}}(\theta)$ projects onto $\ker \tilde H_{\omega m}(\theta)$, $\dot\theta(t) = P_{\mathrm{RNS}}(\theta(t))\zeta(t)$ yields $\tilde H_{\omega m}(\theta(t))\dot\theta(t) = 0$. Because $\tilde H_\omega(\theta) \succ 0$ is invertible, $\omega_0^{(0)}(t) = 0$ identically for all $t \in [0, T]$, whence $\dot R_0 = R_0[\omega_0^{(0)}]_\times = 0$ and $R_0(t) \equiv R_0(0)$. For part 2, $P_{\mathrm{RNS}}^2 = P_{\mathrm{RNS}}$ is idempotent, so $\dot\theta \in \mathcal{N}_{\mathrm{RNS}}(\theta)$ automatically; full row rank $k$ of $J_{\mathrm{task}} P_{\mathrm{RNS}}$ implies $(J_{\mathrm{task}} P_{\mathrm{RNS}})(J_{\mathrm{task}} P_{\mathrm{RNS}})^+ = I_k$, giving $J_{\mathrm{task}}\dot\theta = (J_{\mathrm{task}} P_{\mathrm{RNS}})(J_{\mathrm{task}} P_{\mathrm{RNS}})^+ \dot x_{\mathrm{task},d} = \dot x_{\mathrm{task},d}$.

## Depends on

- [Reaction null-space (RNS) of a redundant free-floating space manipulator](reaction-null-space-definition-and-existence.md)
- [Reduced joint-space dynamics and Schur-complement inertia of a free-floating manipulator](reduced-free-floating-manipulator-dynamics-and-schur-complement.md)

## Proof depends on

- [Reaction null-space (RNS) of a redundant free-floating space manipulator](reaction-null-space-definition-and-existence.md)
- [Holonomic center-of-mass conservation and barycentric reduction of a space manipulator](holonomic-center-of-mass-conservation-and-barycentric-reduction.md)

## Sources

- D. N. Nenchev, K. Yoshida, P. Vichitkulsawat, and M. Uchiyama, *Reaction null-space control of flexible structure mounted manipulator systems*, IEEE Transactions on Robotics and Automation 15(6) (1999), 1011–1023, [doi:10.1109/70.817666](https://doi.org/10.1109/70.817666), Sections II–III.
- K. Yoshida and D. N. Nenchev, *A general formulation of under-actuated manipulator systems*, in *Robotics Research: The Eighth International Symposium*, Springer, 1998, [doi:10.1007/978-1-4471-1580-9_4](https://doi.org/10.1007/978-1-4471-1580-9_4), Section 3 (Zero-reaction maneuver).
