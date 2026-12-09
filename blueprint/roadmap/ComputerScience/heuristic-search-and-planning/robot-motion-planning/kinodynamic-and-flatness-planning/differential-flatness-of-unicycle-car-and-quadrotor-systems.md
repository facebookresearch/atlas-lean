# Differential flatness of unicycle, car, and quadrotor systems

Three canonical robotic vehicles are differentially flat on their regular operating domains: the planar unicycle and rear-axle car have flat output $y_f = (x, y)$ (for $v > 0$), and the 3D quadrotor has flat output $(p, \psi) \in \mathbb{R}^3 \times \mathbb{R}$ whenever total thrust is positive and the thrust axis $z_B$ is not parallel to the heading vector $x_C$.

1. **Planar unicycle.** For $\dot x = v\cos\theta$, $\dot y = v\sin\theta$, $\dot\theta = \omega$, on the regular set $v > 0$ the planar position $y_f = (x, y)$ is a flat output:

    $$
    v = \sqrt{\dot x^2 + \dot y^2}, \qquad \theta = \operatorname{atan2}(\dot y, \dot x), \qquad \omega = \frac{\dot x\ddot y - \dot y\ddot x}{\dot x^2 + \dot y^2}.
    $$

2. **Rear-axle car-like robot.** For the kinematic car with wheelbase $\ell > 0$, $\dot x = v\cos\varphi$, $\dot y = v\sin\varphi$, $\dot\varphi = (v/\ell)\tan\delta$, and steering rate $\dot\delta = w$, on the regular set $v > 0$ and $|\delta| < \pi/2$ the flat output $y_f = (x, y)$ recovers $v, \varphi$ as above, $\delta = \arctan(\ell \kappa)$ (curvature $\kappa = (\dot x\ddot y - \dot y\ddot x)/v^3$), and $w = \dot\delta$ (requiring third derivatives of $y_f$).

3. **Three-dimensional quadrotor.** For a rigid quadrotor of mass $m > 0$ and inertia tensor $J \succ 0$ with position $p \in \mathbb{R}^3$, attitude $R = [x_B, y_B, z_B] \in \mathrm{SO}(3)$, body angular rate $\omega$, thrust $f_T > 0$, and body torque $\tau \in \mathbb{R}^3$ obeying $m\ddot p = f_T z_B - m g e_3$, $\dot R = R[\omega]$, $J\dot\omega + \omega \times J\omega = \tau$, the four-dimensional output $\sigma = (p, \psi) \in \mathbb{R}^3 \times \mathbb{R}$ (position and yaw angle) is a flat output on the regular domain where $a = \ddot p + g e_3 \ne 0$ and $z_B = a/\|a\|_2$ is not parallel to the horizontal heading vector $x_C = (\cos\psi, \sin\psi, 0)^\top$:

    $$
    f_T = m\|a\|_2, \qquad z_B = \frac{a}{\|a\|_2}, \qquad y_B = \frac{z_B \times x_C}{\|z_B \times x_C\|_2}, \qquad x_B = y_B \times z_B,
    $$

    the body angular velocity $\omega$ is recovered algebraically from $(p^{(3)}, \dot\psi)$, and the body torque $\tau = J\dot\omega + \omega \times J\omega$ from $(p^{(4)}, \ddot\psi)$.

**Proof.** Parts 1 and 2 follow by differentiating $x(t), y(t)$: $\dot x^2 + \dot y^2 = v^2 > 0$ recovers $v$ and $\theta$ (or $\varphi$), differentiating $\tan\theta = \dot y / \dot x$ gives $\dot\theta = (\dot x\ddot y - \dot y\ddot x)/(\dot x^2 + \dot y^2)$, and for the car $\tan\delta = \ell\dot\varphi / v$ with $\dot\varphi = (\dot x\ddot y - \dot y\ddot x)/v^2$ gives $\delta$ and $w = \dot\delta$. For part 3, $m(\ddot p + g e_3) = f_T z_B$ with $f_T > 0$ and $\|z_B\|_2 = 1$ uniquely fixes $f_T = m\|a\|_2$ and $z_B = a/\|a\|_2$. Whenever $z_B \times x_C \ne 0$, normalizing $z_B \times x_C$ and setting $x_B = y_B \times z_B$ yields a unique right-handed orthonormal frame $R = [x_B, y_B, z_B] \in \mathrm{SO}(3)$ matching yaw $\psi$. Differentiating $m p^{(3)} = \dot f_T z_B + f_T R(\omega \times e_3)$ projects onto $z_B$ for $\dot f_T$ and onto $x_B, y_B$ for $(\omega_x, \omega_y)$, while $\dot\psi$ fixes $\omega_z$; differentiating once more yields $\dot\omega$ and $\tau = J\dot\omega + \omega \times J\omega$ as algebraic functions of $(p, \dots, p^{(4)}, \psi, \dot\psi, \ddot\psi)$.

## Depends on

- [Differentially flat control systems](differentially-flat-control-systems.md)
- [The unicycle satisfies the Lie algebra rank condition and is controllable](../../../../Analysis/control-theory/nonlinear-controllability-and-stabilisation/the-unicycle-satisfies-the-lie-algebra-rank-condition-and-is-controllable.md)
- [Kinematics, turning radius and controllability of a car-like robot](../../../../Analysis/control-theory/nonlinear-controllability-and-stabilisation/kinematics-turning-radius-and-controllability-of-a-car-like-robot.md)

## Proof depends on

- [Differentially flat control systems](differentially-flat-control-systems.md)

## Sources

- M. Fliess, J. Lévine, P. Martin, and P. Rouchon, *Flatness and Defect of Non-Linear Systems: Introductory Theory and Examples*, International Journal of Control 61(6) (1995), 1327–1361, [doi:10.1080/00207179508921959](https://doi.org/10.1080/00207179508921959), differential flatness of nonholonomic cars and mechanical systems.
- D. Mellinger and V. Kumar, *Minimum Snap Trajectory Generation and Control for Quadrotors*, Proceedings of the 2011 IEEE International Conference on Robotics and Automation (ICRA), 2520–2525, [doi:10.1109/ICRA.2011.5980409](https://doi.org/10.1109/ICRA.2011.5980409), differential flatness of 3D quadrotor dynamics.
