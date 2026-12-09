# Reduced joint-space dynamics and Schur-complement inertia of a free-floating manipulator

Eliminating unactuated base accelerations $\ddot x_b$ from the partitioned Euler–Lagrange equations yields reduced joint-space dynamics $H^*(\theta)\ddot\theta + C^*(\theta, \dot\theta)\dot\theta = \tau$, where the Schur-complement inertia $H^* = H_m - H_{bm}^\top H_b^{-1} H_{bm}$ satisfies $0 \prec H^* \preceq H_m$ and preserves skew-symmetry of $\dot H^* - 2C^*$.

Consider a free-floating space manipulator in microgravity with zero external base wrench ($F_b \equiv 0$) and partitioned Euler–Lagrange equations

$$
\begin{pmatrix} H_b & H_{bm} \\ H_{bm}^\top & H_m \end{pmatrix} \begin{pmatrix} \ddot x_b \\ \ddot\theta \end{pmatrix} + \begin{pmatrix} c_b(x_b, \theta, \dot x_b, \dot\theta) \\ c_m(x_b, \theta, \dot x_b, \dot\theta) \end{pmatrix} = \begin{pmatrix} 0 \\ \tau \end{pmatrix},
$$

where the full system inertia matrix $H \succ 0$ is symmetric positive definite. Define the **reduced (generalized) manipulator inertia matrix** as the Schur complement of $H_b$ in $H$:

$$
H^*(\theta) = H_m(\theta) - H_{bm}(\theta)^\top H_b(\theta)^{-1} H_{bm}(\theta) \in \mathbb{R}^{n \times n}.
$$

**Theorem (Schur-complement reduction and passivity preservation).**
1. **Reduced joint-space equations of motion.** Solving the top block for $\ddot x_b = -H_b^{-1}(H_{bm}\ddot\theta + c_b)$ and substituting into the bottom block yields

$$
H^*(\theta)\ddot\theta + c^*(\theta, \dot x_b, \dot\theta) = \tau, \qquad c^* = c_m - H_{bm}^\top H_b^{-1} c_b.
$$

When total system momentum vanishes ($\mathcal{P} \equiv 0$, so $\dot x_b = -H_b^{-1} H_{bm}\dot\theta$), the reduced kinetic energy equals $T(\theta, \dot\theta) = \frac{1}{2}\dot\theta^\top H^*(\theta)\dot\theta$, and $c^*$ takes the Christoffel form $C^*(\theta, \dot\theta)\dot\theta$ derived from $H^*(\theta)$.
2. **Positive definiteness and Loewner dominance.** For every configuration, $H^*(\theta)$ is symmetric positive definite and satisfies the Loewner matrix inequality

$$
0 \prec H^*(\theta) \preceq H_m(\theta),
$$

with strict reduction $v^\top H^* v < v^\top H_m v$ for every joint velocity $v$ with $H_{bm} v \neq 0$ (the arm feels strictly lighter in microgravity than on a fixed base because the base recoils).
3. **Passivity and skew-symmetry.** Under zero momentum ($\mathcal{P} \equiv 0$), the reduced Christoffel matrix $C^*(\theta, \dot\theta)$ satisfies the skew-symmetry identity $\dot H^*(\theta) - 2 C^*(\theta, \dot\theta) = -(\dot H^*(\theta) - 2 C^*(\theta, \dot\theta))^\top$, so the power balance $\frac{d}{dt}\bigl(\frac{1}{2}\dot\theta^\top H^*\dot\theta\bigr) = \dot\theta^\top \tau$ holds identically.

**Proof.** Because $H = \begin{pmatrix} H_b & H_{bm} \\ H_{bm}^\top & H_m \end{pmatrix} \succ 0$, congruent block diagonalization with $L = \begin{pmatrix} I_6 & 0 \\ -H_{bm}^\top H_b^{-1} & I_n \end{pmatrix}$ gives $L H L^\top = \operatorname{diag}(H_b, H^*) \succ 0$, proving $H^* \succ 0$ is symmetric positive definite. Since $H_b^{-1} \succ 0$, $H_{bm}^\top H_b^{-1} H_{bm} \succeq 0$, whence $H^* = H_m - H_{bm}^\top H_b^{-1} H_{bm} \preceq H_m$, with $v^\top H_{bm}^\top H_b^{-1} H_{bm} v > 0$ whenever $H_{bm} v \neq 0$. Under $\mathcal{P} \equiv 0$, substituting $\dot x_b = -H_b^{-1} H_{bm}\dot\theta$ into $T = \frac{1}{2}(\dot x_b^\top, \dot\theta^\top) H (\dot x_b; \dot\theta)$ yields $T = \frac{1}{2}\dot\theta^\top H^*(\theta)\dot\theta$ directly; by the standard open-chain skew-symmetry theorem applied to the reduced kinetic energy $\frac{1}{2}\dot\theta^\top H^*(\theta)\dot\theta$, $\dot H^* - 2 C^*$ is skew-symmetric and $\dot T = \dot\theta^\top \tau$.

## Depends on

- [Euler–Lagrange manipulator equation of an open chain](../robot-dynamics-and-control/euler-lagrange-manipulator-equation-of-an-open-chain.md)
- [Positive definiteness of the manipulator mass matrix](../robot-dynamics-and-control/positive-definiteness-of-the-manipulator-mass-matrix.md)
- [Skew-symmetry of mass-rate minus twice Coriolis matrix](../robot-dynamics-and-control/skew-symmetry-of-mass-rate-minus-twice-coriolis-matrix.md)
- [Partitioned block inertia matrix and microgravity Lagrangian of a space manipulator](partitioned-block-inertia-matrix-of-a-space-manipulator.md)
- [Conservation of total linear and angular momentum for a free-floating space manipulator](conservation-of-linear-and-angular-momentum-in-microgravity.md)

## Proof depends on

- [Positive definiteness of the manipulator mass matrix](../robot-dynamics-and-control/positive-definiteness-of-the-manipulator-mass-matrix.md)
- [Skew-symmetry of mass-rate minus twice Coriolis matrix](../robot-dynamics-and-control/skew-symmetry-of-mass-rate-minus-twice-coriolis-matrix.md)
- [Partitioned block inertia matrix and microgravity Lagrangian of a space manipulator](partitioned-block-inertia-matrix-of-a-space-manipulator.md)
- [Conservation of total linear and angular momentum for a free-floating space manipulator](conservation-of-linear-and-angular-momentum-in-microgravity.md)

## Sources

- E. Papadopoulos and S. Dubowsky, *On the nature of control algorithms for free-floating space manipulators*, IEEE Transactions on Robotics and Automation 7(6) (1991), 750–758, [doi:10.1109/70.105384](https://doi.org/10.1109/70.105384), Sections II–III (Reduced inertia matrix and control equivalence).
- Y. Xu and H.-Y. Shum, *Dynamic control and coupling of a free-flying space robot system*, Journal of Robotic Systems 11(7) (1994), 573–589, [doi:10.1002/rob.4620110702](https://doi.org/10.1002/rob.4620110702), Section 2 (Passivity and reduced Lagrangian).
