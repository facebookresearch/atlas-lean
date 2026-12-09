# Conservation of total linear and angular momentum for a free-floating space manipulator

Under zero external forces and torques on a free-floating space manipulator in microgravity, total inertial linear momentum $P$ and angular momentum $L_0$ are conserved, giving the exact first-order momentum equation $H_b \dot x_b + H_{bm}\dot\theta = \mathcal{P}_0$ and base-velocity map $\dot x_b = -H_b^{-1} H_{bm}\dot\theta + H_b^{-1}\mathcal{P}_0$.

Consider a free-floating space manipulator in microgravity governed by the partitioned Euler–Lagrange equations with zero external base wrench ($F_b \equiv 0 \in \mathbb{R}^6$) and internal joint actuation torques $\tau \in \mathbb{R}^n$:

$$
\begin{pmatrix} H_b & H_{bm} \\ H_{bm}^\top & H_m \end{pmatrix} \begin{pmatrix} \ddot x_b \\ \ddot\theta \end{pmatrix} + \begin{pmatrix} c_b \\ c_m \end{pmatrix} = \begin{pmatrix} 0 \\ \tau \end{pmatrix}.
$$

Define the **total inertial linear momentum** $P = \sum_{i=0}^n m_i v_i \in \mathbb{R}^3$ and **total inertial angular momentum** about the base center of mass $r_0$, $L_0 = \sum_{i=0}^n \bigl(I_i \omega_i + m_i (r_i - r_0) \times v_i\bigr) \in \mathbb{R}^3$ (and about the inertial origin $O$, $L_O = L_0 + r_0 \times P$).

**Theorem (Microgravity momentum conservation and base-velocity elimination).** Along every $C^2$ trajectory of the free-floating space manipulator with zero external forces and torques ($F_b \equiv 0$) and arbitrary internal joint torques $\tau(t) \in \mathbb{R}^n$:
1. **Exact momentum conservation.** Both total linear momentum $P(t) \equiv P(0)$ and total inertial angular momentum about the origin $L_O(t) \equiv L_O(0)$ are constant for all $t$, and the stacked momentum vector about the base $\mathcal{P}(t) = \begin{pmatrix} P(t) \\ L_0(t) \end{pmatrix} = \begin{pmatrix} P(0) \\ L_O(0) - r_0(t) \times P(0) \end{pmatrix}$ satisfies

$$
H_b(x_b, \theta)\,\dot x_b + H_{bm}(x_b, \theta)\,\dot\theta = \mathcal{P}(t).
$$

2. **Unique base-velocity elimination.** Because $H_b(x_b, \theta) \succ 0$ is everywhere invertible, the base velocity is uniquely determined by the joint velocities and conserved momentum:

$$
\dot x_b = -H_b(x_b, \theta)^{-1} H_{bm}(x_b, \theta)\,\dot\theta + H_b(x_b, \theta)^{-1}\mathcal{P}(t).
$$

In particular, when the system starts at rest ($\mathcal{P}(0) = 0$), $\mathcal{P}(t) \equiv 0$ identically and $\dot x_b = -H_b^{-1} H_{bm}\,\dot\theta$ is linear and homogeneous in $\dot\theta$.

**Proof.** Because all joint actuator forces and torques are internal action–reaction pairs between adjacent links, summing Newton's second law and Euler's angular-momentum law over links $i = 0, \dots, n$ cancels every internal joint wrench identically, giving $\dot P = 0$ and $\dot L_O = 0$ (equivalently, $\mathrm{SE}(3)$-invariance of the microgravity kinetic energy $T$ yields the six conserved Noether momentum components). Expanding $P = \sum_{i=0}^n m_i (v_0 + \omega_0 \times (r_i - r_0) + J_{v,i}\dot\theta)$ and $L_0 = \sum_{i=0}^n (I_i(\omega_0 + J_{\omega,i}\dot\theta) + m_i(r_i - r_0)\times(v_0 + \omega_0\times(r_i - r_0) + J_{v,i}\dot\theta))$ collects directly into $H_b \dot x_b + H_{bm}\dot\theta = (P^\top, L_0^\top)^\top = \mathcal{P}(t)$. Multiplying on the left by $H_b^{-1}$ yields the unique base-velocity expression.

## Depends on

- [The angular momentum balance law is equivalent to Euler's equations](../rigid-bodies-and-mechanisms/rigid-body-motion-angular-momentum-and-euler-s-e/deriv-com-angular-momentum-eq-iff-euler.md)
- [Lie-algebraic Newton–Euler equations of a rigid body](../robot-dynamics-and-control/lie-algebraic-newton-euler-equations-of-a-rigid-body.md)
- [Euler–Lagrange manipulator equation of an open chain](../robot-dynamics-and-control/euler-lagrange-manipulator-equation-of-an-open-chain.md)
- [Partitioned block inertia matrix and microgravity Lagrangian of a space manipulator](partitioned-block-inertia-matrix-of-a-space-manipulator.md)

## Proof depends on

- [The angular momentum balance law is equivalent to Euler's equations](../rigid-bodies-and-mechanisms/rigid-body-motion-angular-momentum-and-euler-s-e/deriv-com-angular-momentum-eq-iff-euler.md)
- [Euler–Lagrange manipulator equation of an open chain](../robot-dynamics-and-control/euler-lagrange-manipulator-equation-of-an-open-chain.md)
- [Partitioned block inertia matrix and microgravity Lagrangian of a space manipulator](partitioned-block-inertia-matrix-of-a-space-manipulator.md)

## Sources

- Y. Umetani and K. Yoshida, *Resolved motion rate control of space manipulators with generalized Jacobian matrix*, IEEE Transactions on Robotics and Automation 5(3) (1989), 303–314, [doi:10.1109/70.34766](https://doi.org/10.1109/70.34766), Section II, Eqs. (6)–(10).
- E. Papadopoulos and S. Dubowsky, *On the nature of control algorithms for free-floating space manipulators*, IEEE Transactions on Robotics and Automation 7(6) (1991), 750–758, [doi:10.1109/70.105384](https://doi.org/10.1109/70.105384), Section II.
