# Fréchet differentiability of the control-to-state map

**Fréchet differentiability of the control-to-state map** (Fornoni, Theorems 5.3 and 5.5).
Assume `N ∈ {2, 3}`, `Ω = {ρΩ < 0}` is a bounded connected `C²` domain, `T > 0`, hypotheses
A1–A7, B1, B2, no chemotaxis (`χ = 0`), C4, C5 (compatible `H²` initial data `φ₀, σ₀` with
fields), and let `(ū, v̄) ∈ L^∞(Q_T)²` with `‖ū‖_{L^∞}, ‖v̄‖_{L^∞} < R` and strong solution
`(φ̄, μ̄, σ̄)`. Then:
1. for all `du, dv ∈ L²(Q_T)` the linearised system (`Model.IsLinearizedSolution`) has a weak
   solution `(ξ, η, ϱ)`, and
2. any two such solutions agree a.e. on `Q_T`;
3. some `K` has `‖ξ‖_W + ‖η‖_{L^∞(L²) ∩ L²(H¹)} + ‖ϱ‖_W ≤ K (‖du‖_{L²(Q_T)} + ‖dv‖_{L²(Q_T)})` for
   all of them (`weakNorm`, `linftyL2Norm`);
4. for every `ε > 0` there is `δ > 0` such that for `du, dv ∈ L^∞(Q_T)` with
   `‖ū + du‖_{L^∞}, ‖v̄ + dv‖_{L^∞} < R` and `‖du‖_{L²(Q_T)} + ‖dv‖_{L²(Q_T)} < δ`, every strong
   solution `(φ, μ, σ)` for `(ū + du, v̄ + dv)` and the linearised solution `(ξ, η, ϱ)` for
   `(du, dv)` satisfy `‖φ - φ̄ - ξ‖_W + ‖μ - μ̄ - η‖_{L^∞(L²) ∩ L²(H¹)} + ‖σ - σ̄ - ϱ‖_W ≤
   ε (‖du‖_{L²(Q_T)} + ‖dv‖_{L²(Q_T)})`, with `‖·‖_W` the norm of
   `H¹(0,T; H¹(Ω)*) ∩ C⁰([0,T]; L²) ∩ L²(0,T; H¹)`.

## Sources

- M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204, Theorems 5.3 and 5.5.
