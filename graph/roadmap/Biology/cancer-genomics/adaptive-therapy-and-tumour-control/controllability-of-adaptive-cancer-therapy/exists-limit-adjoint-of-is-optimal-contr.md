# Limit adjoint system and variational inequality at an optimal therapy

Let `D` be the
data of the double-obstacle phase-field tumor control problem with the sparsity functional
`g(u) = ∑ᵢ ∫₀ᵀ ‖uᵢ(t, ·)‖_{L²(Ω)} dt`, satisfying `D.Assumptions`: `Ω ⊆ ℝ³` is a bounded connected
open set with `C^∞` boundary and `T > 0`; `α, β, χ > 0`; `F₂ ∈ C⁵` with Lipschitz `F₂'`;
`P, h ∈ C³` are nonnegative with bounded derivatives of order `0` to `3`; `u̲ᵢ < ûᵢ`;
`b₁, b₂, κ ≥ 0` and `b₀ > 0`; `φ̂_Ω ∈ L²(Ω)` and `φ̂_Q ∈ L²(Q)`;
`μ₀, σ₀ ∈ H¹(Ω) ∩ L^∞(Ω)`, `φ₀ ∈ W₀` and `|φ₀| ≤ c < 1` a.e. in `Ω`. Let `u` be an optimal control
with weak state `S`. Then there are an adjoint quadruple `A = (p, q, r, Λ)` solving the limit
adjoint system (5.54)–(5.57) with `p, r ∈ X`, `q ∈ L^∞(0, T; L²(Ω)) ∩ L²(0, T; H¹(Ω))` and
`Λ ∈ 𝒬*`, and a subgradient `l ∈ ∂g(u)` in `L²(Q)²`, such that the variational inequality
(5.59) holds with `d = (-h(φ) p, r)`.

## Sources

- P. Colli, A. Signori, J. Sprekels, arXiv:2104.09814 (2021), Theorem 5.2.
