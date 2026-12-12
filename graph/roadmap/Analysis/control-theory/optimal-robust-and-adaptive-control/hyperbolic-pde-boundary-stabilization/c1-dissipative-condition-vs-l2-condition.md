# Coron–Bastin C¹ exponential stabilization and sharp gap between ρ∞ and ρ₁

The stronger boundary dissipativity condition $\rho_\infty(K) < 1$ yields local exponential stability directly in the $C^1([0, L])$ norm via weighted $L^p$ Lyapunov functionals as $p \to \infty$, whereas for general sign-mixed coupling matrices one can have $\rho_1(K) < 1 < \rho_\infty(K)$, separating $H^2$ and $C^1$ boundary conditions.

Consider the 1D quasilinear hyperbolic system $\partial_t \xi + \Lambda(\xi)\, \partial_x \xi = 0$ on $(0, L) \times (0, \infty)$ with $C^2$ boundary condition $(\xi_+(0, t), \xi_-(L, t))^\top = G(\xi_+(L, t), \xi_-(0, t))^\top$, $G(0) = 0$, and $K = DG(0)$.

1. (**$C^1$ exponential stability under $\rho_\infty(K) < 1$.**) If $\rho_\infty(K) = \rho(|K|) < 1$, then there exist $\delta > 0$, $C \ge 1$, and $\gamma > 0$ such that every compatible initial datum $\xi_0 \in C^1([0, L]; \mathbb{R}^n)$ with $\|\xi_0\|_{C^1([0, L])} \le \delta$ generates a unique global $C^1$ solution satisfying

$$
\|\xi(\cdot, t)\|_{C^1([0, L])} \le C\, e^{-\gamma t}\, \|\xi_0\|_{C^1([0, L])} \qquad \text{for all } t \ge 0.
$$

2. (**Sharp gap between $\rho_1$ and $\rho_\infty$.**) For uncoupled $2 \times 2$ local boundary feedback (anti-diagonal $K = \begin{pmatrix} 0 & k_0 \\ k_L & 0 \end{pmatrix}$), the invariants coincide: $\rho(K) = \rho_1(K) = \rho_\infty(K) = \sqrt{|k_0 k_L|}$. For general sign-mixed boundary matrices (already at $n = 2$, such as $K = \frac{9}{10\sqrt{2}} \begin{pmatrix} 1 & 1 \\ -1 & 1 \end{pmatrix}$ with $\rho_1(K) = 0.9 < 1 < 0.9\sqrt{2} = \rho_\infty(K)$, as well as for $n \ge 3$ nonlocal boundary couplings), $\rho_1(K) < 1$ can hold while $\rho_\infty(K) > 1$: the $H^2$ Lyapunov theorem still applies, whereas the $C^1$ dissipative condition $\rho_\infty(K) < 1$ fails.

## Depends on

- [Linear diagonal hyperbolic system and boundary dissipativity invariants ρ₁ and ρ∞](linear-hyperbolic-system-boundary-coupling-matrix.md)
- [Coron–Bastin–d'Andréa-Novel H² exponential stabilization of quasilinear hyperbolic systems](dissipative-boundary-condition-h2-stabilization-quasilinear.md)

## Proof depends on

- [Linear diagonal hyperbolic system and boundary dissipativity invariants ρ₁ and ρ∞](linear-hyperbolic-system-boundary-coupling-matrix.md)
- [Coron–Bastin–d'Andréa-Novel H² exponential stabilization of quasilinear hyperbolic systems](dissipative-boundary-condition-h2-stabilization-quasilinear.md)

## Sources

- [J.-M. Coron and G. Bastin, Dissipative boundary conditions for one-dimensional quasi-linear hyperbolic systems: Lyapunov stability for the $C^1$-norm, *SIAM J. Control Optim.* 53 (2015), 1464–1483](https://doi.org/10.1137/14097080X), Theorems 1.1 and 1.2 and Section 4.
- [G. Bastin and J.-M. Coron, *Stability and Boundary Stabilization of 1-D Hyperbolic Systems*, Birkhäuser, 2016](https://doi.org/10.1007/978-3-319-32062-5), Chapter 4, Sections 4.5–4.6.
