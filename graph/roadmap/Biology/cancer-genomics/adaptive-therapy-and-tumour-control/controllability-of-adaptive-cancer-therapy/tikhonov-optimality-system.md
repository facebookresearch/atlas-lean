# Optimality system for the Tikhonov reconstruction of early tumour states

Assume the
standing hypotheses A1–A6 (`StandingAssumptions d`), weights `l₁, l₂, a₁, a₂ ≥ 0` not all zero,
measurements `φm, σm ∈ L²(Ω)`, `F ∈ C³(ℝ)` with `SplitConvexA4 F s` for some `s ∈ [2, 4]`, and
`P, h ∈ W^{2,∞}(ℝ)` (`IsW2Infty`). Write `‖(δφ, δσ)‖² = ∫_Ω (δφ² + |Dδφ|² + δσ²)` for
`δφ ∈ H¹(Ω)` with gradient `Dδφ` and `δσ ∈ L²(Ω)`. Then:

1. (Differentiability of the solution map.) For every `φ₀ ∈ H¹(Ω)` (with gradient `Dφ₀`),
   `σ₀ ∈ L²(Ω)` and weak solution `(φ, μ, σ)` with these data: for every increment
   `(δφ, δσ)` the linearised system (`IsLinearizedSolution`) has a solution `(ξ, η, ρ)`, and any
   two solutions agree a.e. (`ξ t`, `ρ t` in `Ω` for every `t ∈ [0, T]`, and `η` in `Q_T`); some
   `C` bounds `∫_Ω (ξ(T)² + ρ(T)²) ≤ C ‖(δφ, δσ)‖²`; and for every `ε > 0` there is `δ > 0` such
   that `‖(δφ, δσ)‖ < δ`, a weak solution `(φ', μ', σ')` with data `(φ₀ + δφ, σ₀ + δσ)` and a
   linearised solution `(ξ, η, ρ)` give
   `(∫_Ω ((φ'(T) - φ(T) - ξ(T))² + (σ'(T) - σ(T) - ρ(T))²))^{1/2} ≤ ε ‖(δφ, δσ)‖`.
   The well-posedness of the linearised system for these increments is cited from Theorem 5.5,
   which uses its solutions for increments in `V × H` under C3–C4, without B1.
2. (Adjoint system.) For every admissible `(φ₀, σ₀)` (with gradient `Dφ₀`) and weak solution
   `(φ, μ, σ)` with these data, the adjoint system (`IsAdjointSolution`) with final data
   `l₁ (φ(T) - φm)`, `l₂ (σ(T) - σm)` has a solution `(p, q, r)`, and any two solutions agree a.e.
   (`p t`, `r t` in `Ω` for every `t ∈ [0, T]`, and `q` in `Q_T`).
3. (Variational inequality.) If admissible `(φ₀, σ₀)` (with gradient `Dφ₀`) and a weak solution
   `(φ, μ, σ)` with these data have Tikhonov functional at most that of every admissible
   `(ψ₀, ς₀)` and every weak solution with data `(ψ₀, ς₀)`, and `(p, q, r)` solves the adjoint
   system for `(φ, μ, σ)`, then for every admissible `(ψ₀, ς₀)` (with gradient `Dψ₀`)
   `∫_Ω (p(0) (ψ₀ - φ₀) + a₁ (F'(φ₀) (ψ₀ - φ₀) + Dφ₀ · (Dψ₀ - Dφ₀)) +`
   `(r(0) + a₂ σ₀) (ς₀ - σ₀)) ≥ 0`.

## Sources

- Agosti, Beretta, Cavaterra, Fornoni and Rocca, arXiv:2409.15925, Theorems 5.4, 5.5, 5.6 and 5.8.
