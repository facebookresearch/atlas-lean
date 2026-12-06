# Lossless convexification of nonconvex control magnitude constraints

For a controllable linear system $\dot x = A x + B u + c$ with annular control bounds $0 < \rho_1 \le \|u\|_2 \le \rho_2$ and convex strictly increasing cost $\int_0^T \phi(\|u\|_2)\,dt$, relaxing $\|u\|_2 \le \sigma \in [\rho_1, \rho_2]$ yields a convex problem whose optima satisfy $\|u^\star(t)\|_2 = \sigma^\star(t)$ a.e. whenever $x_f$ is unreachable with $\|u\|_2 \le \rho_1$.

Consider the fixed-horizon linear optimal control problem on $[0, T]$ ($T > 0$) with $(A, B)$ controllable ($A \in \mathbb{R}^{n \times n}$, $B \in \mathbb{R}^{n \times m}$), constant drift $c \in \mathbb{R}^n$, boundary states $x(0) = x_0$, $x(T) = x_f$, convex strictly increasing $C^1$ running cost $\phi : [\rho_1, \rho_2] \to \mathbb{R}$, and nonconvex lower-bounded thrust constraint $0 < \rho_1 \le \|u(t)\|_2 \le \rho_2$:

$$
\min_{u} \; \int_0^T \phi\big(\|u(t)\|_2\big)\,dt \qquad \text{subject to} \quad \dot x = A x + B u + c,\;\; \rho_1 \le \|u(t)\|_2 \le \rho_2.
$$

Introduce a scalar slack control $\sigma : [0, T] \to [\rho_1, \rho_2]$ and form the **convexified problem** minimizing $\int_0^T \phi(\sigma(t))\,dt$ subject to $\dot x = A x + B u + c$, $\|u(t)\|_2 \le \sigma(t)$, and $\rho_1 \le \sigma(t) \le \rho_2$.

**Theorem (Açıkmeşe–Blackmore, 2011).** Assume $(A, B)$ is controllable and that $x_f$ is not reachable from $x_0$ at time $T$ by any measurable control $u$ satisfying $\|u(t)\|_2 \le \rho_1$ almost everywhere. Then every optimal solution $(x^\star, u^\star, \sigma^\star)$ of the convexified problem satisfies

$$
\|u^\star(t)\|_2 = \sigma^\star(t) \in [\rho_1, \rho_2] \qquad \text{for almost every } t \in [0, T],
$$

and $(x^\star, u^\star)$ is a global optimum of the original nonconvex optimal control problem.

**Proof.** Form the Pontryagin Hamiltonian of the convexified problem with multiplier $\nu_0 \ge 0$ and costate $\dot\lambda = -A^\top\lambda$:

$$
H(x, u, \sigma, \lambda, \nu_0) = \lambda^\top(Ax + Bu + c) - \nu_0 \phi(\sigma).
$$

Pointwise maximization over $\|u\|_2 \le \sigma \in [\rho_1, \rho_2]$ separates as

$$
\max_{\sigma \in [\rho_1, \rho_2]} \big(\sigma \|B^\top \lambda(t)\|_2 - \nu_0 \phi(\sigma)\big),
$$

achieved uniquely on the boundary $\|u^\star(t)\|_2 = \sigma^\star(t)$ by aligning $u^\star(t)$ with $B^\top\lambda(t)$ whenever $B^\top\lambda(t) \ne 0$. Because $\lambda(t) = e^{-A^\top t}\lambda(0)$ is real-analytic and $(A, B)$ is controllable, $B^\top e^{-A^\top t}\lambda(0)$ cannot vanish on a set of positive Lebesgue measure unless $\lambda(0) = 0$. If $\lambda(0) = 0$ (so $\lambda \equiv 0$), Pontryagin nontriviality $(\nu_0, \lambda) \ne 0$ forces $\nu_0 > 0$, and because $\phi$ is strictly increasing, maximizing $-\nu_0\phi(\sigma)$ over $[\rho_1, \rho_2]$ forces $\sigma^\star(t) = \rho_1$ and hence $\|u^\star(t)\|_2 \le \rho_1$ a.e., contradicting non-reachability of $x_f$ under $\|u\|_2 \le \rho_1$. Therefore $\lambda(0) \ne 0$, so $B^\top\lambda(t) \ne 0$ almost everywhere, forcing $\|u^\star(t)\|_2 = \sigma^\star(t)$ a.e. Because every nonconvex feasible trajectory $(x, u)$ is feasible for the relaxation with $\sigma = \|u\|_2$ and identical cost, optimality in the relaxation implies global optimality in the nonconvex problem.

## Depends on

- [Primer-vector conditions for minimum-fuel bounded-thrust transfer](../../../../Analysis/control-theory/optimal-robust-and-adaptive-control/minimum-fuel-space-trajectories/primer-vector-conditions-for-minimum-fuel-bounded-thrust-transfer.md)

## Proof depends on

- [Primer-vector conditions for minimum-fuel bounded-thrust transfer](../../../../Analysis/control-theory/optimal-robust-and-adaptive-control/minimum-fuel-space-trajectories/primer-vector-conditions-for-minimum-fuel-bounded-thrust-transfer.md)
- [Linear system controllability via the Kalman rank condition](../../../../Analysis/control-theory/controllability-of-linear-systems/is-controllable-on-iff-kalman.md)

## Sources

- B. Açıkmeşe and L. Blackmore, *Lossless Convexification of a Class of Optimal Control Problems with Non-Convex Control Constraints*, Automatica 47(2) (2011), 341–347, [doi:10.1016/j.automatica.2010.10.037](https://doi.org/10.1016/j.automatica.2010.10.037), lossless convexification of nonconvex control magnitude constraints for LTI systems.
- B. Açıkmeşe and S. R. Ploen, *Convex Programming Approach to Powered Descent Guidance for Mars Landing*, Journal of Guidance, Control, and Dynamics 30(5) (2007), 1353–1366, [doi:10.2514/1.27553](https://doi.org/10.2514/1.27553), convex powered descent guidance via lossless convexification.
- L. Blackmore, B. Açıkmeşe, and J. M. Carson III, *Lossless Convexification of Control Constraints for a Class of Nonlinear Optimal Control Problems*, Systems & Control Letters 61(8) (2012), 863–870, [doi:10.1016/j.sysconle.2012.04.010](https://doi.org/10.1016/j.sysconle.2012.04.010), extension of lossless convexification to nonlinear optimal control.
