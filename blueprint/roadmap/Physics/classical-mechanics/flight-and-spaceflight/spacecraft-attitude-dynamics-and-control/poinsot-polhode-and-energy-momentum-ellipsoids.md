# Poinsot polhode and energy–momentum ellipsoids of a torque-free rigid body

For a torque-free rigid body with principal moments $0 < I_1 \le I_2 \le I_3$, the momentum polhode is defined as the intersection of the angular-momentum sphere $\|L\|^2 = L_0^2$ and the rotational kinetic-energy ellipsoid $L^\top I^{-1} L = 2T$ in body angular-momentum space.

Let a rigid body have principal inertia tensor $I = \operatorname{diag}(I_1, I_2, I_3)$ with $0 < I_1 \le I_2 \le I_3$, body-frame angular velocity $\omega = (\omega_1, \omega_2, \omega_3)^\top \in \mathbb{R}^3$, and body angular momentum $L = I\omega = (I_1\omega_1, I_2\omega_2, I_3\omega_3)^\top$. Along any solution of the torque-free Euler equations

$$
I\dot\omega + \omega \times (I\omega) = 0,
$$

both the rotational kinetic energy $T = \frac{1}{2}\omega^\top I\omega = \frac{1}{2}L^\top I^{-1} L \ge 0$ and the squared angular momentum magnitude $L_0^2 = \|L\|^2 = I_1^2\omega_1^2 + I_2^2\omega_2^2 + I_3^2\omega_3^2 \ge 0$ are constant.

For $T > 0$ and $L_0 > 0$, the **angular-momentum sphere** $\mathcal{S}(L_0)$ and **energy ellipsoid** $\mathcal{E}(T)$ in body angular-momentum space are

$$
\mathcal{S}(L_0) = \{L \in \mathbb{R}^3 : \|L\|^2 = L_0^2\}, \qquad \mathcal{E}(T) = \left\{L \in \mathbb{R}^3 : \frac{L_1^2}{I_1} + \frac{L_2^2}{I_2} + \frac{L_3^2}{I_3} = 2T\right\}.
$$

Their intersection $\mathcal{P}(L_0, T) = \mathcal{S}(L_0) \cap \mathcal{E}(T)$ is the **momentum polhode** (equivalently, its preimage under $I$ in $\omega$-space is the **Poinsot polhode**). Nonemptiness of $\mathcal{P}(L_0, T)$ is equivalent to the sharp energy–momentum bounds

$$
\frac{L_0^2}{2 I_3} \le T \le \frac{L_0^2}{2 I_1},
$$

with equality on the left (respectively right) attained if and only if $L$ aligns with the major-inertia eigenspace $\ker(I - I_3\,\mathrm{Id}_3)$ (respectively minor-inertia eigenspace $\ker(I - I_1\,\mathrm{Id}_3)$). When $0 < I_1 < I_2 < I_3$, the critical energy level $T = L_0^2/(2 I_2)$ consists of two great-circle-like separatrix ellipses joining the two intermediate-axis equilibria $L = \pm L_0 e_2$ and partitioning $\mathcal{S}(L_0)$ into four open regions of closed periodic polhodes encircling the major and minor axes.

## Depends on

- [The angular momentum balance law is equivalent to Euler's equations](../../rigid-bodies-and-mechanisms/rigid-body-motion-angular-momentum-and-euler-s-e/deriv-com-angular-momentum-eq-iff-euler.md)
- [Torque-free motion conserves rotational energy and ‖L‖²](../../rigid-bodies-and-mechanisms/rigid-body-motion-angular-momentum-and-euler-s-e/torque-free-conserved.md)

## Proof depends on

- [Torque-free motion conserves rotational energy and ‖L‖²](../../rigid-bodies-and-mechanisms/rigid-body-motion-angular-momentum-and-euler-s-e/torque-free-conserved.md)

## Background

- [Global existence of torque-free rigid-body attitude motion](../../../../Analysis/ordinary-differential-equations/mechanical-and-engineering-models/torque-free-rigid-body-motion/global-existence-of-torque-free-rigid-body-attitude-motion.md): global existence and invariance of torque-free solutions

## Sources

- V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd edition, Springer, 1989, [doi:10.1007/978-1-4757-2063-1](https://doi.org/10.1007/978-1-4757-2063-1), Chapter 6, Section 29 (Poinsot geometric description of rigid-body motion).
- F. L. Markley and J. L. Crassidis, *Fundamentals of Spacecraft Attitude Determination and Control*, Springer, 2014, [doi:10.1007/978-1-4939-0802-8](https://doi.org/10.1007/978-1-4939-0802-8), Section 3.3.3 (Polhode and energy–momentum ellipsoids).
