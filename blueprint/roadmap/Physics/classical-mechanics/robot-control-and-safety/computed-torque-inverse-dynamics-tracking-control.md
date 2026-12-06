# Computed-torque inverse-dynamics trajectory tracking

For an $n$-joint manipulator $M(q)\ddot q + C(q, \dot q)\dot q + g(q) = \tau$ with invertible mass matrix $M(q) \succ 0$ and a $C^2$ reference trajectory $q_d(t)$, the computed-torque inverse-dynamics feedback law cancels nonlinear terms to yield exact decoupled linear error dynamics $\ddot e + K_d \dot e + K_p e = 0$ and global exponential tracking whenever $K_p, K_d \succ 0$.

Consider an $n$-DOF rigid manipulator obeying $M(q)\ddot q + h(q, \dot q) = \tau$, where $M : \mathbb{R}^n \to \mathbb{R}^{n \times n}$ is continuous and symmetric positive definite for all $q \in \mathbb{R}^n$ and $h(q, \dot q) = C(q, \dot q)\dot q + g(q)$ is continuous. Fix a $C^2$ reference trajectory $q_d : [0, \infty) \to \mathbb{R}^n$, define the tracking error $e(t) = q_d(t) - q(t)$, and choose symmetric positive-definite gain matrices $K_p, K_d \in \mathbb{R}^{n \times n}$. Apply the **computed-torque (inverse-dynamics) controller**

$$
\tau = M(q)\big(\ddot q_d + K_d \dot e + K_p e\big) + h(q, \dot q).
$$

Then:

1. **Exact feedback linearization.** Every $C^2$ closed-loop solution satisfies the linear time-invariant error differential equation

    $$
    \ddot e + K_d \dot e + K_p e = 0.
    $$

2. **Global exponential stability.** The error system matrix

    $$
    A_e = \begin{bmatrix} 0 & I_n \\ -K_p & -K_d \end{bmatrix} \in \mathbb{R}^{2n \times 2n}
    $$

    is Hurwitz, so there exist constants $C \ge 1$ and $\lambda > 0$ depending only on $(K_p, K_d)$ such that every closed-loop solution exists for all $t \ge 0$ and satisfies $\|(e(t), \dot e(t))\|_2 \le C e^{-\lambda t}\|(e(0), \dot e(0))\|_2$.

**Proof.** Substituting $\tau$ into $M(q)\ddot q + h(q, \dot q) = \tau$ cancels $h(q, \dot q)$ and yields $M(q)(\ddot q - \ddot q_d - K_d \dot e - K_p e) = 0$. Since $M(q) \succ 0$ is invertible, $\ddot e + K_d \dot e + K_p e = 0$, proving part 1. For part 2, if $A_e (u, v)^\top = \mu (u, v)^\top$ with $(u, v) \ne 0$ and $\mu \in \mathbb{C}$, then $v = \mu u$ ($u \ne 0$) and $(\mu^2 I_n + \mu K_d + K_p)u = 0$; taking the Hermitian inner product with $u$ gives $a \mu^2 + b \mu + c = 0$ with $a = \|u\|_2^2 > 0$, $b = u^* K_d u > 0$, and $c = u^* K_p u > 0$, forcing $\operatorname{Re}(\mu) < 0$. Hence $A_e$ is Hurwitz, and linear ODE exponential stability gives part 2.

## Depends on

- [The forward dynamics of a robot as a control-affine state-space system](../robot-dynamics-and-control/the-forward-dynamics-of-a-robot-as-a-control-affine-state-space-system.md)

## Proof depends on

- [The forward dynamics of a robot as a control-affine state-space system](../robot-dynamics-and-control/the-forward-dynamics-of-a-robot-as-a-control-affine-state-space-system.md)
- [Linear ODE asymptotic stability](../../../Analysis/ordinary-differential-equations/lyapunov-s-indirect-method/linear-ode-asymptotic-stability.md)

## Background

- [Feedback linearization of single-input systems](../../../Analysis/control-theory/nonlinear-controllability-and-stabilisation/feedback-linearization-of-single-input-systems.md): general nonlinear feedback linearization theory.

## Sources

- K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*, Cambridge University Press, 2017, [doi:10.1017/9781316661239](https://doi.org/10.1017/9781316661239), Section 11.4.2 (motion control of a multi-joint robot, computed-torque control).
- R. M. Murray, Z. Li, and S. S. Sastry, *A Mathematical Introduction to Robotic Manipulation*, CRC Press, 1994, [doi:10.1201/9781315136370](https://doi.org/10.1201/9781315136370), Chapter 4, Section 4.5.2, Proposition 4.8 (computed torque control), pp. 190–193.
