# Bang–off–bang structure of minimum-fuel linear thruster control

For a controllable LTI spacecraft translation plant $\dot x = Ax + Bu$ with bounded thrust $\|u(t)\|_2 \le u_{\max}$ minimizing $\int_0^{t_f} \|u(t)\|_2\,dt$, any normal Pontryagin extremal switches between full thrust and coasting according to $\|B^\top \lambda(t)\|_2 \gtrless 1$, with finitely many switches whenever singular arcs ($\|B^\top \lambda\|_2 \equiv 1$) are excluded.

Consider the fixed-time minimum-fuel linear optimal control problem on $[0, t_f]$ ($t_f > 0$): minimize the integrated thrust norm (propellant proxy)

$$
J(u) = \int_0^{t_f} \|u(t)\|_2\,dt
$$

subject to $\dot x(t) = A x(t) + B u(t)$ ($A \in \mathbb{R}^{n \times n}$, $B \in \mathbb{R}^{n \times m}$), boundary states $x(0) = x_0$, $x(t_f) = x_f$, and Euclidean thrust bound $\|u(t)\|_2 \le u_{\max}$ ($u_{\max} > 0$). Let $p(t) = B^\top \lambda(t) \in \mathbb{R}^m$ denote the **primer vector** derived from the adjoint trajectory $\dot\lambda = -A^\top \lambda$, i.e., $\lambda(t) = e^{-A^\top t}\lambda(0)$.

**Theorem (Minimum-fuel bang–off–bang optimality).** Along any normal extremal ($\lambda_0 = -1$) of the Pontryagin maximum principle:
1. **Switching law.** Defining the scalar switching function $S(t) = \|p(t)\|_2 - 1$, the optimal thrust vector satisfies almost everywhere on $[0, t_f]$:

$$
u^\star(t) = \begin{cases} u_{\max}\,\dfrac{p(t)}{\|p(t)\|_2}, & \|p(t)\|_2 > 1 \quad (\text{full thrust}), \\[8pt] 0, & \|p(t)\|_2 < 1 \quad (\text{coast arc}). \end{cases}
$$

2. **Exclusion of singular arcs.** Because $t \mapsto \|p(t)\|_2^2 = \lambda(0)^\top e^{-At} B B^\top e^{-A^\top t} \lambda(0)$ is real analytic on $[0, t_f]$, the singular set $\{t \in [0, t_f] : \|p(t)\|_2 = 1\}$ is either finite (yielding a piecewise-continuous **bang–off–bang** thrust profile with finitely many switchings) or equals the entire interval $[0, t_f]$. If $\operatorname{rank}[B, AB, \dots, A^{n-1}B] = n$ and $A$ has no eigenvalues on the imaginary axis (including $0$, since a zero eigenvalue — as in a double integrator — or a purely imaginary pair can support a constant-norm primer trajectory $p(t) = B^\top e^{-A^\top t}\lambda(0)$), then $\|p(t)\|_2 \equiv 1$ is impossible and every normal optimal thrust profile is bang–off–bang with finitely many switches.

**Proof.** With $\lambda_0 = -1$, the control Hamiltonian is $H = \lambda^\top Ax + p(t)^\top u - \|u\|_2$. By Cauchy–Schwarz, $p(t)^\top u - \|u\|_2 \le (\|p(t)\|_2 - 1)\|u\|_2$ with equality if and only if $u$ is a nonnegative scalar multiple of $p(t)$ whenever $u \neq 0$. Maximizing $(\|p(t)\|_2 - 1)\|u\|_2$ over $0 \le \|u\|_2 \le u_{\max}$ forces $\|u^\star(t)\|_2 = u_{\max}$ with $u^\star(t) = u_{\max}\,p(t)/\|p(t)\|_2$ when $\|p(t)\|_2 > 1$, and $u^\star(t) = 0$ when $\|p(t)\|_2 < 1$. Because $t \mapsto \|p(t)\|_2^2 - 1$ is real analytic on $\mathbb{R}$, by the identity theorem for real analytic functions its zeros on the compact interval $[0, t_f]$ are isolated (hence finite in number) unless $\|p(t)\|_2 \equiv 1$ identically on $[0, t_f]$.

## Depends on

- [Delta-v cost of a sequence of burns](../mission-resource-ledgers-and-burn-costs/burn-cost.md)
- [Fuel consumption follows the delta-v cost, not the net change](../mission-resource-ledgers-and-burn-costs/fuel-burn-cost.md)
- [Pontryagin maximum principle for fixed-time optimal control](pontryagin-maximum-principle-for-fixed-time-optimal-control.md)

## Proof depends on

- [Pontryagin maximum principle for fixed-time optimal control](pontryagin-maximum-principle-for-fixed-time-optimal-control.md)

## Background

- [Primer-vector conditions for minimum-fuel bounded-thrust transfer](../../../../Analysis/control-theory/optimal-robust-and-adaptive-control/minimum-fuel-space-trajectories/primer-vector-conditions-for-minimum-fuel-bounded-thrust-transfer.md): nonlinear variable-mass primer-vector counterpart in general smooth gravity fields

## Sources

- M. Athans and P. L. Falb, *Optimal Control: An Introduction to the Theory and Its Applications*, McGraw-Hill, 1966, Chapter 8, Sections 8.2–8.5 (Fuel-optimal linear systems and bang–off–bang switching).
- D. Liberzon, *Calculus of Variations and Optimal Control Theory: A Concise Introduction*, Princeton University Press, 2012, [doi:10.2307/j.ctvcm4g0s](https://doi.org/10.2307/j.ctvcm4g0s), Section 4.3 (Bang–bang and singular controls).
- L. W. Neustadt, *A general theory of minimum-fuel space trajectories*, Journal of the Society for Industrial and Applied Mathematics Series A Control 3(2) (1965), 317–356, [doi:10.1137/0303023](https://doi.org/10.1137/0303023), Sections 2–4.
