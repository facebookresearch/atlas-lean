# Admissible acceleration interval and maximum velocity curve

A manipulator follows a fixed geometric path under box torque limits. At each point of the phase plane of path position and path speed, only some path accelerations are possible. This page describes that set of admissible accelerations and the part of the phase plane where it is nonempty.

Let $q : [0, 1] \to \mathbb{R}^n$ be a $C^2$ geometric joint path with $q'(s) \ne 0$, and let $s : [0, T] \to [0, 1]$ be an increasing $C^2$ time scaling ($\dot s \ge 0$, $s(0) = 0$, $s(T) = 1$). Substituting $\dot q = q'(s)\dot s$ and $\ddot q = q'(s)\ddot s + q''(s)\dot s^2$ into the manipulator equation $M(q)\ddot q + C(q, \dot q)\dot q + g(q) = \tau$ yields the **path-projected dynamics**

$$
m(s)\ddot s + c(s)\dot s^2 + g_p(s) = \tau, \qquad \tau^{\min} \le \tau \le \tau^{\max},
$$

where $m(s) = M(q(s))q'(s)$, $c(s) = M(q(s))q''(s) + C(q(s), q'(s))q'(s)$, and $g_p(s) = g(q(s))$ in $\mathbb{R}^n$, with $i$-th components $m_i(s)$, $c_i(s)$, $g_{p,i}(s)$. Here $\tau^{\min}, \tau^{\max} \in \mathbb{R}^n$ are the box torque limits. Assume static holdability along the path: $\tau_i^{\min} < g_{p,i}(s) < \tau_i^{\max}$ for all $s \in [0, 1]$ and $i = 1, \dots, n$.

For each joint $i$ with $m_i(s) \ne 0$, dividing the $i$-th component of the torque constraint by $m_i(s)$ gives $L_i(s, \dot s) \le \ddot s \le U_i(s, \dot s)$. Here, when $m_i(s) > 0$, $L_i(s, \dot s) = (\tau_i^{\min} - c_i(s)\dot s^2 - g_{p,i}(s))/m_i(s)$ and $U_i(s, \dot s) = (\tau_i^{\max} - c_i(s)\dot s^2 - g_{p,i}(s))/m_i(s)$. When $m_i(s) < 0$, the roles of $\tau_i^{\min}$ and $\tau_i^{\max}$ are exchanged. For a joint $i$ with $m_i(s) = 0$, the $i$-th torque constraint does not involve $\ddot s$. It reads $\tau_i^{\min} \le c_i(s)\dot s^2 + g_{p,i}(s) \le \tau_i^{\max}$, and we call it the **zero-$m_i$ constraint** of joint $i$. Set $L(s, \dot s) = \max_{m_i(s) \ne 0} L_i(s, \dot s)$ and $U(s, \dot s) = \min_{m_i(s) \ne 0} U_i(s, \dot s)$, where a maximum over no joints is $-\infty$ and a minimum over no joints is $+\infty$. The **admissible acceleration set** at $(s, \dot s)$, with $\dot s \ge 0$, is the set of $\ddot s$ for which some $\tau$ with $\tau^{\min} \le \tau \le \tau^{\max}$ satisfies the path-projected dynamics. Let $\dot s_{\max}(s) = \sup\{\dot s \ge 0 : \text{the admissible acceleration set at } (s, \dot s) \text{ is nonempty}\} \in [0, \infty]$.

**Theorem (Admissible acceleration interval and maximum velocity curve).** At each $(s, \dot s)$ where every joint with $m_i(s) = 0$ satisfies its zero-$m_i$ constraint, eliminating $\tau$ across all $n$ joints yields an interval $L(s, \dot s) \le \ddot s \le U(s, \dot s)$ as the admissible acceleration set, with each $L_i, U_i$ affine in $\dot s^2$. At any other $(s, \dot s)$, the admissible acceleration set is empty. Under static holdability, $L(s, 0) < 0 < U(s, 0)$ and $\dot s_{\max}(s) \in (0, \infty]$. The admissible acceleration set is nonempty precisely on the phase-plane region $0 \le \dot s \le \dot s_{\max}(s)$, read as $\dot s \ge 0$ when $\dot s_{\max}(s) = \infty$. When $\dot s_{\max}(s)$ is finite, the region is bounded there by the **maximum velocity curve** $\dot s = \dot s_{\max}(s)$, where $L(s, \dot s) = U(s, \dot s)$ or a zero-$m_i$ constraint binds.

## Depends on

- [Joint torque limits as intervals of path acceleration](../../../../Physics/classical-mechanics/mechatronics/actuator-torque-limits-along-a-prescribed-path.md)
- [The forward dynamics of a robot as a control-affine state-space system](../../../../Physics/classical-mechanics/robot-dynamics-and-control/the-forward-dynamics-of-a-robot-as-a-control-affine-state-space-system.md)

## Proof depends on

- [Joint torque limits as intervals of path acceleration](../../../../Physics/classical-mechanics/mechatronics/actuator-torque-limits-along-a-prescribed-path.md)

## Proof sketch

If $m_i(s) \ne 0$, dividing the $i$-th component of $\tau^{\min} \le m\ddot s + c\dot s^2 + g_p \le \tau^{\max}$ by $m_i(s)$ yields $L_i \le \ddot s \le U_i$, a pair of affine inequalities in $(\ddot s, \dot s^2)$. If $m_i(s) = 0$, the $i$-th component is the zero-$m_i$ constraint, which does not involve $\ddot s$. The components of $\tau$ are constrained independently, so the admissible acceleration set is the intersection of these conditions. It is $[L, U]$ when every zero-$m_i$ constraint holds and empty otherwise. Static holdability gives $L_i(s, 0) < 0 < U_i(s, 0)$ for every $i$ with $m_i(s) \ne 0$, and it makes every zero-$m_i$ constraint strict at $\dot s = 0$. Write $\beta = \dot s^2$. Nonemptiness is the conjunction of the inequalities $L_i(s, \cdot) \le U_j(s, \cdot)$ over $i, j$ with $m_i(s), m_j(s) \ne 0$, together with the zero-$m_i$ constraints. Each of these is affine in $\beta$ and strict at $\beta = 0$. Their solution set in $\beta \ge 0$ is therefore a closed interval $[0, \beta^\ast]$ with $\beta^\ast \in (0, \infty]$, and $\dot s_{\max}(s) = \sqrt{\beta^\ast}$. When $\beta^\ast < \infty$, one of these inequalities holds with equality at $\beta^\ast$. It is either a zero-$m_i$ constraint, or $L_i = U_j$ with $i \ne j$, which forces $L = U$. (For $i = j$ the inequality reads $\tau_i^{\min} \le \tau_i^{\max}$, which holds strictly.)

## Sources

- J. E. Bobrow, S. Dubowsky, and J. S. Gibson, *Time-Optimal Control of Robotic Manipulators Along Specified Paths*, International Journal of Robotics Research 4(3) (1985), 3–17, [doi:10.1177/027836498500400301](https://doi.org/10.1177/027836498500400301), the phase-plane bounds on path acceleration and the limit (maximum velocity) curve.
- K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*, Cambridge University Press, 2017, [doi:10.1017/9781316661239](https://doi.org/10.1017/9781316661239), Section 9.4.1 (the $(s, \dot s)$ phase plane).
