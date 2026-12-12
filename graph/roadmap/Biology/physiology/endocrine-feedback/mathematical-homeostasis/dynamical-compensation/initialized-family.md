# Initialized Family

A parametrized initialized family of input–output systems `ẋ = f(x, u, p)`, `y = h(x, u, p)`,
with states in `X ⊆ ℝⁿ`, input values in `U ⊆ ℝᵐ`, outputs in `Y ⊆ ℝ^q` and parameters in `P ⊆ ℝˢ`.
It requires `h(x, u, p) ∈ Y` whenever `x ∈ X`, `u ∈ U` and `p ∈ P`, and an initial state
`initialState p ∈ X` for each `p ∈ P`. For every admissible input `u`, every `ξ ∈ X` and every
`p ∈ P`, the flow `t ↦ φ(t, ξ, u, p) = flow u ξ p t` is a solution from `ξ` (`IsSolution`) and
agrees for `t ≥ 0` with every other such solution. No condition is imposed at negative times.
