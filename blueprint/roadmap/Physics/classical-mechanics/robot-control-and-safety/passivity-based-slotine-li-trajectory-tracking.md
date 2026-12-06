# Passivity-based Slotine–Li trajectory tracking control

Exploiting the skew-symmetry of $\dot M(q) - 2C(q, \dot q)$ without inverting $M(q)$, the non-adaptive Slotine–Li composite-velocity controller $\tau = M(q)\ddot q_r + C(q, \dot q)\dot q_r + g(q) - K_d s$ with sliding error $s = \dot q - \dot q_r = \dot{\tilde q} + \Lambda \tilde q$ achieves global exponential tracking for $C^1$ dynamics with uniformly bounded $M(q)$.

Consider an $n$-DOF manipulator $M(q)\ddot q + C(q, \dot q)\dot q + g(q) = \tau$ with $C^1$ functions $M, C, g$, uniform bounds $0 < m_{\min} I_n \preceq M(q) \preceq m_{\max} I_n$, and skew-symmetry of $\dot M(q) - 2C(q, \dot q)$ along trajectories, tracking a $C^2$ reference trajectory $q_d : [0, \infty) \to \mathbb{R}^n$ with $q_d, \dot q_d, \ddot q_d$ continuous. Define $\tilde q = q - q_d$, choose symmetric positive-definite matrices $\Lambda, K_d \in \mathbb{R}^{n \times n}$, set $\dot q_r = \dot q_d - \Lambda \tilde q$ and $s = \dot q - \dot q_r = \dot{\tilde q} + \Lambda \tilde q$, and apply the **non-adaptive Slotine–Li controller**

$$
\tau = M(q)\ddot q_r + C(q, \dot q)\dot q_r + g(q) - K_d s.
$$

Then every closed-loop solution exists globally for all $t \ge 0$ and satisfies:

1. **Exact Lyapunov dissipation.** The quadratic storage function $V(t) = \frac{1}{2} s(t)^\top M(q(t)) s(t)$ satisfies

    $$
    \dot V(t) = -s(t)^\top K_d s(t) \le -\frac{2\lambda_{\min}(K_d)}{m_{\max}} V(t).
    $$

2. **Global exponential convergence.** $\|s(t)\|_2 \le \sqrt{m_{\max}/m_{\min}}\, e^{-\alpha t} \|s(0)\|_2$ with $\alpha = \lambda_{\min}(K_d)/m_{\max} > 0$, and because $\dot{\tilde q} + \Lambda \tilde q = s$ is a stable linear filter with Hurwitz matrix $-\Lambda$, both $\tilde q(t) \to 0$ and $\dot{\tilde q}(t) \to 0$ exponentially as $t \to \infty$.

**Proof.** Because $M, C, g$ are $C^1$ and $M(q) \succeq m_{\min} I_n$, the closed-loop state-space vector field is locally Lipschitz. Subtracting $\tau$ from the manipulator equation gives $M(q)\dot s + C(q, \dot q) s + K_d s = 0$. Differentiating $V = \frac{1}{2} s^\top M(q) s$ yields

$$
\dot V = s^\top M(q)\dot s + \frac{1}{2} s^\top \dot M(q) s = -s^\top K_d s + \frac{1}{2} s^\top\big(\dot M(q) - 2C(q, \dot q)\big) s = -s^\top K_d s,
$$

where the skew-symmetric quadratic form vanishes identically. Using

$$
s^\top K_d s \ge \lambda_{\min}(K_d)\|s\|_2^2 \ge \frac{2\lambda_{\min}(K_d)}{m_{\max}} V
$$

and Grönwall's inequality gives $V(t) \le e^{-2\alpha t} V(0)$ and hence exponential decay of $\|s(t)\|_2$ on the maximal existence interval. Solving the linear ODE $\dot{\tilde q} + \Lambda \tilde q = s(t)$ by variation of constants with $\|e^{-\Lambda t}\|_2 \le e^{-\lambda_{\min}(\Lambda) t}$ bounds $\|\tilde q(t)\|_2$ and $\|\dot{\tilde q}(t)\|_2 = \|s(t) - \Lambda\tilde q(t)\|_2$ on every finite horizon $[0, T]$, preventing finite-time blow-up so every solution exists for all $t \ge 0$ and decays exponentially to $(0, 0)$.

## Depends on

- [The forward dynamics of a robot as a control-affine state-space system](../robot-dynamics-and-control/the-forward-dynamics-of-a-robot-as-a-control-affine-state-space-system.md)
- [Power cancellation for the Christoffel correction](../../../Analysis/control-theory/mechanical-systems-and-passivity/christoffel-cancellation-dot-product-eq.md)

## Proof depends on

- [The forward dynamics of a robot as a control-affine state-space system](../robot-dynamics-and-control/the-forward-dynamics-of-a-robot-as-a-control-affine-state-space-system.md)
- [Power cancellation for the Christoffel correction](../../../Analysis/control-theory/mechanical-systems-and-passivity/christoffel-cancellation-dot-product-eq.md)
- [Solutions of locally Lipschitz ODEs that leave every compact set](../../../Analysis/ordinary-differential-equations/maximal-solutions-and-global-existence/ode-maximal-solution-exit-compact.md)

## Background

- [PD control with gravity compensation drives a robot to a setpoint](../robot-dynamics-and-control/pd-control-with-gravity-compensation-drives-a-robot-to-a-setpoint.md): setpoint regulation special case.

## Sources

- J.-J. E. Slotine and W. Li, *On the Adaptive Control of Robot Manipulators*, International Journal of Robotics Research 6(3) (1987), 49–59, [doi:10.1177/027836498700600303](https://doi.org/10.1177/027836498700600303), passivity-based composite-velocity tracking control.
