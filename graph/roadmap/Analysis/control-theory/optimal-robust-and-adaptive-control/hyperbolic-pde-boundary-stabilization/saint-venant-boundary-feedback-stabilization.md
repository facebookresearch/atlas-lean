# Exponential boundary feedback stabilization of the 1D Saint-Venant equations

For a subcritical 1D Saint-Venant canal reach with uniform or backwater steady flow, local proportional sluice-gate boundary feedback acting on the Riemann invariants at $x = 0$ and $x = L$ exponentially stabilizes the steady state in $H^2(0, L)$ and $C^1([0, L])$.

Let $L > 0$, $g > 0$, $S_b \ge 0$, $C_f \ge 0$, and let $(H^*, V^*)$ be a subcritical steady state ($H^* > 0$, $0 < V^* < \sqrt{g H^*}$) of the 1D Saint-Venant balance laws on $[0, L]$. In shifted Riemann invariant coordinates

$$
\xi_1 = (V - V^*) + 2\bigl(\sqrt{g H} - \sqrt{g H^*}\bigr), \qquad \xi_2 = (V - V^*) - 2\bigl(\sqrt{g H} - \sqrt{g H^*}\bigr),
$$

with speeds $\lambda_1^* = V^* + \sqrt{g H^*} > 0$ and $\lambda_2^* = \sqrt{g H^*} - V^* > 0$, apply local proportional boundary feedback controls $\xi_1(0, t) = k_0\, \xi_2(0, t)$ and $\xi_2(L, t) = k_L\, \xi_1(L, t)$ (corresponding to local proportional water-level/discharge actuation at the upstream and downstream gates). Then:

1. (**Horizontal frictionless canal.**) When $S_b = C_f = 0$, the dissipative boundary condition $|k_0 k_L| < 1$ (equivalently $\rho_1(K) = \rho_\infty(K) = \sqrt{|k_0 k_L|} < 1$ for anti-diagonal $K$) is sufficient for local exponential stabilization of $(H^*, V^*)$ in $H^2(0, L)$ (Coron–d'Andréa-Novel–Bastin 2007; Bastin–Coron 2016, Theorem 4.3) and in $C^1([0, L])$ (Coron–Bastin 2015, Theorem 1.1).
2. (**Sloped canal with friction.**) When $S_b > 0$ and $C_f > 0$ with uniform subcritical flow ($F^* = V^* / \sqrt{g H^*} < 1$), there exist explicit local boundary feedback gains $(k_0, k_L)$ achieving local exponential stabilization in $H^2(0, L)$ and $C^1([0, L])$ for arbitrary reach length $L > 0$ (Bastin–Coron 2016, Chapter 5; Hayat 2019; Hayat–Shang 2021).

## Depends on

- [One-dimensional Saint-Venant shallow-water balance laws with slope and friction](saint-venant-equations-with-slope-and-friction.md)
- [Riemann invariants and characteristic coordinates for 2×2 hyperbolic systems](riemann-invariants-and-characteristic-coordinates.md)
- [Coron–Bastin–d'Andréa-Novel H² exponential stabilization of quasilinear hyperbolic systems](dissipative-boundary-condition-h2-stabilization-quasilinear.md)
- [Coron–Bastin C¹ exponential stabilization and sharp gap between ρ∞ and ρ₁](c1-dissipative-condition-vs-l2-condition.md)
- [Hayat–Shang H² exponential stabilization for 2×2 density–velocity balance laws](hayat-shang-h2-stabilization-density-velocity-balance-laws.md)

## Proof depends on

- [One-dimensional Saint-Venant shallow-water balance laws with slope and friction](saint-venant-equations-with-slope-and-friction.md)
- [Riemann invariants and characteristic coordinates for 2×2 hyperbolic systems](riemann-invariants-and-characteristic-coordinates.md)
- [Coron–Bastin–d'Andréa-Novel H² exponential stabilization of quasilinear hyperbolic systems](dissipative-boundary-condition-h2-stabilization-quasilinear.md)
- [Coron–Bastin C¹ exponential stabilization and sharp gap between ρ∞ and ρ₁](c1-dissipative-condition-vs-l2-condition.md)
- [Hayat–Shang H² exponential stabilization for 2×2 density–velocity balance laws](hayat-shang-h2-stabilization-density-velocity-balance-laws.md)

## Sources

- [J.-M. Coron, B. d'Andréa-Novel, and G. Bastin, A strict Lyapunov function for boundary control of hyperbolic systems of conservation laws, *IEEE Trans. Automat. Control* 52 (2007), 2–11](https://doi.org/10.1109/TAC.2006.887903), Section IV.
- [J.-M. Coron and G. Bastin, Dissipative boundary conditions for one-dimensional quasi-linear hyperbolic systems: Lyapunov stability for the $C^1$-norm, *SIAM J. Control Optim.* 53 (2015), 1464–1483](https://doi.org/10.1137/14097080X), Theorem 1.1.
- [G. Bastin and J.-M. Coron, *Stability and Boundary Stabilization of 1-D Hyperbolic Systems*, Birkhäuser, 2016](https://doi.org/10.1007/978-3-319-32062-5), Chapter 4, Theorem 4.3 and Chapter 5, Section 5.4.
- [A. Hayat and P. Shang, Exponential stability of density-velocity systems with boundary conditions and source term for the $H^2$ norm, *J. Math. Pures Appl.* 153 (2021), 187–212](https://doi.org/10.1016/j.matpur.2021.07.001), Section 1.2, Corollary 1.4.
