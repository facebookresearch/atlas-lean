# Global stability of primal-dual congestion control without delay

When source rates follow gradient ascent on utilities and link queue prices follow projected gradient descent on excess capacity, the coupled primal–dual fluid system is globally asymptotically stable in the absence of feedback delay.

In the [Kelly NUM model](network-utility-maximization-primal-and-dual.md) with strictly concave, increasing, $C^2$ utilities $U_r : (0, \infty) \to \mathbb{R}$ ($U_r'(x_r) \to \infty$ as $x_r \to 0^+$), link capacities $C_j > 0$, positive rate gains $\kappa_r(x_r) > 0$, and positive link gains $\gamma_j > 0$, consider the *primal–dual congestion control* differential equations (Srikant; Wen and Arcak):

$$
\dot{x}_r = \kappa_r(x_r)\bigl(U_r'(x_r) - q_r\bigr), \qquad \dot{p}_j = \gamma_j \bigl(y_j - C_j\bigr)_{p_j}^+,
$$

where $q_r = \sum_{j \in r} p_j$ is the aggregate price along route $r$, $y_j = \sum_{r : j \in r} x_r$ is the aggregate flow on link $j$, and $(z)_{p}^+$ equals $z$ when $p > 0$ and $\max(z, 0)$ when $p = 0$.

**Theorem (Global Stability of Delay-Free Primal–Dual Congestion Control).** Let $(x^*, p^*)$ be a KKT saddle point of the NUM problem $\mathrm{SYSTEM}(U, A, C)$ ($U_r'(x_r^*) = q_r^*$, $y_j^* \le C_j$, $p_j^* \ge 0$, $p_j^*(y_j^* - C_j) = 0$). Then the storage function

$$
V(x, p) = \sum_{r \in R} \int_{x_r^*}^{x_r} \frac{\xi - x_r^*}{\kappa_r(\xi)}\,d\xi + \frac{1}{2} \sum_{j \in J} \frac{(p_j - p_j^*)^2}{\gamma_j}
$$

satisfies $\dot{V}(x, p) \le 0$ along all trajectories with $x(0) > 0, p(0) \ge 0$ (strictly negative whenever $x \ne x^*$). Hence $x(t) \to x^*$ globally as $t \to \infty$ (and $(x(t), p(t)) \to (x^*, p^*)$ when $A$ has full row rank on active bottlenecks).

## Proof sketch

Compute $\dot{V}$ directly along trajectories: using $(p_j - p_j^*)(y_j - C_j)_{p_j}^+ \le (p_j - p_j^*)(y_j - C_j)$ (checked at $p_j = 0, y_j < C_j$ where $-p_j^*(y_j - C_j) \ge 0$) and $p_j^*(y_j^* - C_j) = 0$, the cross terms $-(x - x^*)^\top A^\top (p - p^*) + (p - p^*)^\top (A x - A x^*)$ cancel identically. The remaining terms yield

$$
\dot{V}(x, p) \le \sum_{r \in R} (x_r - x_r^*)\bigl(U_r'(x_r) - U_r'(x_r^*)\bigr) + \sum_{j \in J} p_j (y_j^* - C_j) \le 0,
$$

because $U_r'$ is strictly decreasing and $p_j \ge 0, y_j^* \le C_j$. [LaSalle's invariance principle](../../../../Analysis/ordinary-differential-equations/lyapunov-s-direct-method/lasalle-s-invariance-principle/lasalle-invariant.md) yields global convergence of $x(t)$ to the unique primal optimum $x^*$.

## Depends on

- [Kelly network utility maximization primal and dual decomposition](network-utility-maximization-primal-and-dual.md)
- [Global stability of Kelly's primal congestion control algorithm](kelly-primal-congestion-control-stability.md)
- [Global stability of Kelly's dual shadow-price congestion control algorithm](kelly-dual-congestion-control-stability.md)

## Proof depends on

- [Kelly network utility maximization primal and dual decomposition](network-utility-maximization-primal-and-dual.md)
- [LaSalle's invariance principle](../../../../Analysis/ordinary-differential-equations/lyapunov-s-direct-method/lasalle-s-invariance-principle/lasalle-invariant.md)

## Sources

- J. T. Wen and M. Arcak, "A Unifying Passivity Framework for Network Flow Control", *IEEE Transactions on Automatic Control* 49(2):162–174, 2004, [doi:10.1109/TAC.2003.822858](https://doi.org/10.1109/TAC.2003.822858), Section III, Theorem 1.
- R. Srikant, *The Mathematics of Internet Congestion Control*, Birkhäuser, 2004, [doi:10.1007/978-0-8176-8216-3](https://doi.org/10.1007/978-0-8176-8216-3), Section 3.4.
