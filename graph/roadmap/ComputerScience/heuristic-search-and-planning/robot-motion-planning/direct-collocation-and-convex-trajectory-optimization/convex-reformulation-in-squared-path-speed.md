# Convex reformulation in squared path speed

A manipulator with box torque limits must traverse a fixed geometric path in minimum time. This is an optimal control problem over the time scaling of the path. This page rewrites that problem in terms of the squared path speed, taken as a function of path position.

Let $q : [0, 1] \to \mathbb{R}^n$ be a $C^2$ geometric joint path with $q'(s) \ne 0$, and let $s : [0, T] \to [0, 1]$ be an increasing $C^2$ time scaling ($\dot s \ge 0$, $s(0) = 0$, $s(T) = 1$). Substituting $\dot q = q'(s)\dot s$ and $\ddot q = q'(s)\ddot s + q''(s)\dot s^2$ into the manipulator equation $M(q)\ddot q + C(q, \dot q)\dot q + g(q) = \tau$ yields the **path-projected dynamics**

$$
m(s)\ddot s + c(s)\dot s^2 + g_p(s) = \tau, \qquad \tau^{\min} \le \tau \le \tau^{\max},
$$

where $m(s) = M(q(s))q'(s)$, $c(s) = M(q(s))q''(s) + C(q(s), q'(s))q'(s)$, and $g_p(s) = g(q(s))$ in $\mathbb{R}^n$. Here $\tau^{\min}, \tau^{\max} \in \mathbb{R}^n$ are the box torque limits. Assume static holdability along the path: $\tau_i^{\min} < g_{p,i}(s) < \tau_i^{\max}$ for all $s \in [0, 1]$ and $i = 1, \dots, n$, where $g_{p,i}(s)$ is the $i$-th component of $g_p(s)$. Fix feasible boundary speeds $\dot s_0 \ge 0$ at $s = 0$ and $\dot s_1 \ge 0$ at $s = 1$. The traversal time is $T$. The squared path speed $b(s) = \dot s(s)^2$ and the path acceleration $a(s) = \ddot s(s)$ are taken as functions of $s$.

**Theorem (Convex reformulation in squared path speed).** Changing variables to $b(s) = \dot s(s)^2 \ge 0$ and $a(s) = \ddot s(s) = \frac{1}{2} b'(s)$ transforms the minimum-time objective and all torque constraints into the convex optimization problem $\min_{b \ge 0} \; T(b) = \int_0^1 \frac{ds}{\sqrt{b(s)}}$ subject to $\tau^{\min} \le \tfrac{1}{2} m(s) b'(s) + c(s) b(s) + g_p(s) \le \tau^{\max}$, $b(0) = \dot s_0^2$, $b(1) = \dot s_1^2$.

## Depends on

- [The forward dynamics of a robot as a control-affine state-space system](../../../../Physics/classical-mechanics/robot-dynamics-and-control/the-forward-dynamics-of-a-robot-as-a-control-affine-state-space-system.md)

## Proof depends on

None.

## Proof sketch

Substituting $\dot s = \sqrt{b(s)}$ gives $dt = ds / \sqrt{b(s)}$ and $\ddot s = \dot s \frac{d\dot s}{ds} = \frac{1}{2} b'(s)$. This makes every torque constraint affine in $(b, b')$, while $b \mapsto b^{-1/2}$ is strictly convex and strictly decreasing on $(0, \infty)$.

## Sources

- D. Verscheure, B. Demeulenaere, J. Swevers, J. De Schutter, and M. Diehl, *Time-Optimal Path Tracking for Robots: A Convex Optimization Approach*, IEEE Transactions on Automatic Control 54(10) (2009), 2318–2327, [doi:10.1109/tac.2009.2028959](https://doi.org/10.1109/tac.2009.2028959), the reformulation of time-optimal path tracking in $a(s)$ and $b(s)$ as a convex program.
