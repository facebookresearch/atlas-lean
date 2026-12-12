# Time-optimal path parameterization and phase-plane switching

Projecting manipulator dynamics $M(q)\ddot q + C(q, \dot q)\dot q + g(q) = \tau$ onto a fixed geometric path $q(s)$ ($s \in [0, 1]$) under box torque limits $\tau^{\min} \le \tau \le \tau^{\max}$ reduces minimum-time traversal to a convex optimization problem in squared path speed $b(s) = \dot s^2$ whose optimum rides maximum acceleration and deceleration bounds.

Let $q : [0, 1] \to \mathbb{R}^n$ be a $C^2$ geometric joint path with $q'(s) \ne 0$, and let $s : [0, T] \to [0, 1]$ be an increasing $C^2$ time scaling ($\dot s \ge 0$, $s(0) = 0$, $s(T) = 1$). Substituting $\dot q = q'(s)\dot s$ and $\ddot q = q'(s)\ddot s + q''(s)\dot s^2$ into the manipulator equation yields the **path-projected dynamics**

$$
m(s)\ddot s + c(s)\dot s^2 + g_p(s) = \tau, \qquad \tau^{\min} \le \tau \le \tau^{\max},
$$

where $m(s) = M(q(s))q'(s)$, $c(s) = M(q(s))q''(s) + C(q(s), q'(s))q'(s)$, and $g_p(s) = g(q(s))$ in $\mathbb{R}^n$. Assume static holdability along the path: $\tau_i^{\min} < g_{p,i}(s) < \tau_i^{\max}$ for all $s \in [0, 1]$ and $i = 1, \dots, n$, and fix feasible boundary speeds $b(0) = \dot s_0^2 \ge 0$, $b(1) = \dot s_1^2 \ge 0$.

1. **Admissible acceleration interval and maximum velocity curve.** At each $(s, \dot s)$, eliminating $\tau$ across all $n$ joints yields an interval $L(s, \dot s) \le \ddot s \le U(s, \dot s)$ where

    $$
    L(s, \dot s) = \max_{m_i(s) \ne 0} L_i(s, \dot s), \qquad U(s, \dot s) = \min_{m_i(s) \ne 0} U_i(s, \dot s)
    $$

    (with each $L_i, U_i$ affine in $\dot s^2$). Under static holdability, $L(s, 0) < 0 < U(s, 0)$, so the admissible interval is nonempty precisely on the phase-plane region $0 \le \dot s \le \dot s_{\max}(s)$ (bounded by the **maximum velocity curve** where $L(s, \dot s) = U(s, \dot s)$ or a zero-$m_i$ constraint binds).

2. **Convex reformulation in squared path speed.** Changing variables to $b(s) = \dot s(s)^2 \ge 0$ and $a(s) = \ddot s(s) = \frac{1}{2} b'(s)$ transforms the minimum-time objective and all torque constraints into the convex optimization problem

    $$
    \min_{b \ge 0} \; T(b) = \int_0^1 \frac{ds}{\sqrt{b(s)}} \qquad \text{subject to} \quad \tau^{\min} \le \tfrac{1}{2} m(s) b'(s) + c(s) b(s) + g_p(s) \le \tau^{\max},\;\; b(0) = \dot s_0^2,\;\; b(1) = \dot s_1^2.
    $$

3. **Pointwise maximum speed and bang–bang boundary structure.** Whenever a feasible Lipschitz profile $b$ exists with $T(b) < \infty$, the feasible set is closed under pointwise maxima ($\max(b_1, b_2)$ remains feasible), so there exists a unique pointwise-greatest feasible profile $b^\star$ minimizing $T(b)$ and riding the upper acceleration limit $\ddot s = U(s, \dot s)$, the lower deceleration limit $\ddot s = L(s, \dot s)$, or the maximum-velocity boundary.

**Proof.** For each joint $i$ with $m_i(s) \ne 0$, dividing the $i$-th component of $\tau^{\min} \le m\ddot s + c\dot s^2 + g_p \le \tau^{\max}$ by $m_i(s)$ yields a pair of affine inequalities in $(\ddot s, \dot s^2)$ whose intersection over $i$ defines $[L(s, \dot s), U(s, \dot s)]$. Static holdability makes $b = 0, a = 0$ strictly feasible, and convexity of the polyhedron in $(a, b)$ gives part 1. Substituting $\dot s = \sqrt{b(s)}$ gives $dt = ds / \sqrt{b(s)}$ and $\ddot s = \dot s \frac{d\dot s}{ds} = \frac{1}{2} b'(s)$, making every torque constraint affine in $(b, b')$ while $b \mapsto b^{-1/2}$ is strictly convex and strictly decreasing on $(0, \infty)$, proving part 2. For part 3, if $b_1, b_2$ are feasible Lipschitz profiles, then almost everywhere at $s$ where $b_1(s) \ge b_2(s)$ the derivative of $b_{\max} = \max(b_1, b_2)$ equals $b_1'(s)$ (and equals $b_2'(s)$ where $b_2 > b_1$, agreeing a.e. on $\{b_1 = b_2\}$), so $b_{\max}$ satisfies the exact same pointwise affine inequalities in $(b, b')$ and boundary conditions. Taking the supremum over feasible profiles yields the unique pointwise-greatest feasible profile $b^\star$, which therefore uniquely minimizes the pointwise decreasing integral $T(b)$ and cannot remain strictly inside $(L, U)$ below $\dot s_{\max}$ on any open interval without admitting a locally faster feasible bump.

## Depends on

- [Joint torque limits as intervals of path acceleration](../../../../Physics/classical-mechanics/mechatronics/actuator-torque-limits-along-a-prescribed-path.md)
- [The forward dynamics of a robot as a control-affine state-space system](../../../../Physics/classical-mechanics/robot-dynamics-and-control/the-forward-dynamics-of-a-robot-as-a-control-affine-state-space-system.md)

## Proof depends on

- [Joint torque limits as intervals of path acceleration](../../../../Physics/classical-mechanics/mechatronics/actuator-torque-limits-along-a-prescribed-path.md)

## Background

- [Cubic time scaling of a straight-line joint path](../trajectory-generation-and-time-scaling/cubic-time-scaling-of-a-straight-line-joint-path.md): elementary fixed-duration polynomial time scaling.

## Sources

- J. E. Bobrow, S. Dubowsky, and J. S. Gibson, *Time-Optimal Control of Robotic Manipulators Along Specified Paths*, International Journal of Robotics Research 4(3) (1985), 3–17, [doi:10.1177/027836498500400301](https://doi.org/10.1177/027836498500400301), time-optimal control along specified paths and phase-plane switching.
- D. Verscheure, B. Demeulenaere, J. Swevers, J. De Schutter, and M. Diehl, *Time-Optimal Path Tracking for Robots: A Convex Optimization Approach*, IEEE Transactions on Automatic Control 54(10) (2009), 2318–2327, [doi:10.1109/tac.2009.2028959](https://doi.org/10.1109/tac.2009.2028959), convex reformulation of time-optimal path tracking in squared path speed $b(s)$.
- K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*, Cambridge University Press, 2017, [doi:10.1017/9781316661239](https://doi.org/10.1017/9781316661239), Section 9.4 (time-optimal time scaling).
