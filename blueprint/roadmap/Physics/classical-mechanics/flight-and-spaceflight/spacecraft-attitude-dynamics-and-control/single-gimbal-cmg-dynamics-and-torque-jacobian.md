# Single-gimbal control moment gyroscope dynamics and torque Jacobian

A cluster of $m \ge 3$ single-gimbal control moment gyroscopes (SGCMGs) with constant rotor spin momentum $h_0 > 0$ and gimbal angles $\delta \in \mathbb{T}^m$ generates output torque $-C(\delta)\dot\delta - \omega \times h_{\mathrm{cmg}}(\delta)$, where $C(\delta) = \partial h_{\mathrm{cmg}}/\partial\delta \in \mathbb{R}^{3\times m}$ is the gimbal torque Jacobian.

Consider a rigid spacecraft carrying $m \ge 3$ identical single-gimbal control moment gyroscopes (SGCMGs), each consisting of a rotor spinning at constant angular momentum magnitude $h_0 > 0$ mounted on a single gimbal whose fixed body-frame unit axis is $\hat g_i \in S^2$ ($i = 1, \dots, m$). At gimbal angle $\delta_i \in \mathbb{R}$ (modulo $2\pi$), the $i$-th rotor spin unit vector $\hat h_i(\delta_i) \in S^2$ lies in the plane orthogonal to $\hat g_i$:

$$
\hat h_i(\delta_i) = \cos(\delta_i)\,\hat h_{i,0} + \sin(\delta_i)\,(\hat g_i \times \hat h_{i,0}), \qquad \hat g_i \cdot \hat h_{i,0} = 0,\quad \|\hat h_{i,0}\| = 1.
$$

The **unit output torque axis** of the $i$-th CMG is $\hat t_i(\delta_i) = \frac{d\hat h_i}{d\delta_i} = \hat g_i \times \hat h_i(\delta_i) \in S^2$, forming a right-handed orthonormal triad $(\hat g_i, \hat h_i(\delta_i), \hat t_i(\delta_i))$.

The **total CMG angular momentum** in the body frame is $h_{\mathrm{cmg}}(\delta) = \sum_{i=1}^m h_0 \hat h_i(\delta_i) \in \mathbb{R}^3$. Differentiating with respect to time gives $\dot h_{\mathrm{cmg}} = C(\delta)\,\dot\delta$, where the **$3 \times m$ CMG torque Jacobian matrix** is

$$
C(\delta) = \frac{\partial h_{\mathrm{cmg}}}{\partial \delta}(\delta) = h_0 \bigl[\hat t_1(\delta_1) \;\cdots\; \hat t_m(\delta_m)\bigr] \in \mathbb{R}^{3 \times m}.
$$

Neglecting gimbal-inertia reaction torques relative to the gyroscopic output torque $h_0 \dot\delta_i$ (the standard torque-amplification regime), the spacecraft attitude dynamics read

$$
J \dot\omega + \omega \times \bigl(J\omega + h_{\mathrm{cmg}}(\delta)\bigr) = -C(\delta)\,\dot\delta + \tau_{\mathrm{ext}}.
$$

Unlike reaction wheels (whose torque matrix $A_w$ is constant), the CMG Jacobian $C(\delta)$ varies continuously with the gimbal configuration $\delta$ and can lose rank ($\operatorname{rank} C(\delta) < 3$) even in the interior of the attainable angular-momentum envelope.

## Depends on

- [The angular momentum balance law is equivalent to Euler's equations](../../rigid-bodies-and-mechanisms/rigid-body-motion-angular-momentum-and-euler-s-e/deriv-com-angular-momentum-eq-iff-euler.md)
- [Three-dimensional spacecraft attitude dynamics with a multi-wheel reaction-wheel array](multi-wheel-reaction-wheel-spacecraft-dynamics.md)

## Proof depends on

- [The angular momentum balance law is equivalent to Euler's equations](../../rigid-bodies-and-mechanisms/rigid-body-motion-angular-momentum-and-euler-s-e/deriv-com-angular-momentum-eq-iff-euler.md)

## Sources

- B. Wie, *Space Vehicle Dynamics and Control*, 2nd edition, AIAA, 2008, [doi:10.2514/4.860119](https://doi.org/10.2514/4.860119), Chapter 8, Sections 8.1–8.2 (Control moment gyroscope dynamics and torque Jacobian).
- H. Kurokawa, *Survey of theory and steering laws of single-gimbal control moment gyros*, Journal of Guidance, Control, and Dynamics 30(5) (2007), 1331–1340, [doi:10.2514/1.27316](https://doi.org/10.2514/1.27316), Section II (SGCMG kinematics and Jacobian).
