# Pointwise maximum speed and bang–bang boundary structure

A manipulator traverses a fixed geometric path under box torque limits, and its motion is described by a squared-speed profile. Among all feasible profiles, which one is time-optimal, and which acceleration bounds does it follow in the phase plane? This page concerns the fastest feasible profile and its structure.

Let $q : [0, 1] \to \mathbb{R}^n$ be a $C^2$ geometric joint path with $q'(s) \ne 0$, traversed by an increasing time scaling $s(t)$ with $\dot s \ge 0$. The **path-projected dynamics** are $m(s)\ddot s + c(s)\dot s^2 + g_p(s) = \tau$ with $\tau^{\min} \le \tau \le \tau^{\max}$. Here $m(s) = M(q(s))q'(s)$, $c(s) = M(q(s))q''(s) + C(q(s), q'(s))q'(s)$ and $g_p(s) = g(q(s))$ come from the manipulator equation $M(q)\ddot q + C(q, \dot q)\dot q + g(q) = \tau$. Assume static holdability along the path: $\tau_i^{\min} < g_{p,i}(s) < \tau_i^{\max}$ for all $s \in [0, 1]$ and $i = 1, \dots, n$. Fix feasible boundary speeds $b(0) = \dot s_0^2 \ge 0$ and $b(1) = \dot s_1^2 \ge 0$. A **profile** is the squared path speed $b(s) = \dot s(s)^2 \ge 0$, with traversal time $T(b) = \int_0^1 ds / \sqrt{b(s)}$. A profile is **feasible** when it satisfies $\tau^{\min} \le \tfrac{1}{2} m(s) b'(s) + c(s) b(s) + g_p(s) \le \tau^{\max}$ and the boundary conditions. At each $(s, \dot s)$, $L(s, \dot s)$ and $U(s, \dot s)$ are the lower and upper ends of the interval of path accelerations $\ddot s$ that the torque limits allow. The phase-plane region where this interval is nonempty is $0 \le \dot s \le \dot s_{\max}(s)$, bounded by the **maximum velocity curve** $\dot s = \dot s_{\max}(s)$.

**Theorem (Pointwise maximum speed and bang–bang boundary structure).** Whenever a feasible Lipschitz profile $b$ exists with $T(b) < \infty$, the feasible set is closed under pointwise maxima ($\max(b_1, b_2)$ remains feasible). So there exists a unique pointwise-greatest feasible profile $b^\star$. It minimizes $T(b)$ and rides the upper acceleration limit $\ddot s = U(s, \dot s)$, the lower deceleration limit $\ddot s = L(s, \dot s)$, or the maximum-velocity boundary.

## Depends on

- [Joint torque limits as intervals of path acceleration](../../../../Physics/classical-mechanics/mechatronics/actuator-torque-limits-along-a-prescribed-path.md)
- [Admissible acceleration interval and maximum velocity curve](admissible-acceleration-interval-and-maximum-vel.md)
- [Convex reformulation in squared path speed](convex-reformulation-in-squared-path-speed.md)

## Proof depends on

- [Admissible acceleration interval and maximum velocity curve](admissible-acceleration-interval-and-maximum-vel.md)
- [Convex reformulation in squared path speed](convex-reformulation-in-squared-path-speed.md)

## Proof sketch

Let $b_1, b_2$ be feasible Lipschitz profiles. Almost everywhere at $s$ where $b_1(s) \ge b_2(s)$, the derivative of $b_{\max} = \max(b_1, b_2)$ equals $b_1'(s)$. It equals $b_2'(s)$ where $b_2 > b_1$, and the two agree a.e. on $\{b_1 = b_2\}$. So $b_{\max}$ satisfies the exact same pointwise affine inequalities in $(b, b')$ and boundary conditions. Taking the supremum over feasible profiles yields the unique pointwise-greatest feasible profile $b^\star$. It therefore uniquely minimizes the pointwise decreasing integral $T(b)$. It cannot remain strictly inside $(L, U)$ below $\dot s_{\max}$ on any open interval without admitting a locally faster feasible bump.

## Sources

- J. E. Bobrow, S. Dubowsky, and J. S. Gibson, *Time-Optimal Control of Robotic Manipulators Along Specified Paths*, International Journal of Robotics Research 4(3) (1985), 3–17, [doi:10.1177/027836498500400301](https://doi.org/10.1177/027836498500400301), the time-optimal phase-plane trajectory switching between maximum acceleration and maximum deceleration.
- K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*, Cambridge University Press, 2017, [doi:10.1017/9781316661239](https://doi.org/10.1017/9781316661239), Section 9.4.2 (the time-scaling algorithm).
