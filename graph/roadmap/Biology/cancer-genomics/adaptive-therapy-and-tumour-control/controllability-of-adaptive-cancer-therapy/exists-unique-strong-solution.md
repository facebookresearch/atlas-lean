# Strong well-posedness

**Strong well-posedness** (Fornoni, Theorem 4.8). Assume `N ∈ {2, 3}`, `Ω = {ρΩ < 0}` is a
bounded connected `C²` domain, `T > 0`, hypotheses A1–A7, B1, B2, B3–B4, B7, no chemotaxis
(`χ = 0`), and compatible initial data `φ₀, σ₀ ∈ H²(Ω)` (condition (4.12),
`Model.IsCompatibleH2`, with fields `Gφ₀, Hφ₀, Gσ₀, Hσ₀`). Then for all controls
`u, v ∈ L^∞(Q_T)` (B5):
1. if moreover `(φ₀, σ₀) ∈ M^{5/3,6}` with gradients `Gφ₀, Gσ₀` (`Model.IsCompatibleWsp` with
   `s = 2 - 2/6`, the initial trace space of the strong class), a strong solution `(φ, μ, σ)`
   exists (`Model.IsStrongSolution`: the state system with
   `φ, μ, σ ∈ W^{1,6}(0,T; L⁶) ∩ C⁰([0,T]; W^{1,6}) ∩ L⁶(0,T; W^{2,6}) ∩ C⁰(Q̄_T)`);
2. any two strong solutions agree a.e. on `Q_T`;
3. for every `R` there is `K` bounding the sum of the strong norms of `φ, μ, σ` by `K` for every
   strong solution with `‖u‖_{L^∞(Q_T)}, ‖v‖_{L^∞(Q_T)} ≤ R`.

## Sources

- M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204, Theorem 4.8 and estimate (4.13).
