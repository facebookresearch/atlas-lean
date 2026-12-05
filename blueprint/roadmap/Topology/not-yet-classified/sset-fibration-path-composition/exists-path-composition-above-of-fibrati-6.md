# Exists path composition₂ above of fibration'

For a simplicial fibration `p : X ⟶ Y` in universe `u`, let `x₀₂, x₁₂ : Δ[1] ⟶ X` satisfy `δ 0
≫ x₀₂ = δ 0 ≫ x₁₂` and `x₀₂ ≫ p = x₁₂ ≫ p`. There are an edge `x₀₁ : Δ[1] ⟶ X` and `b : Y
_⦋0⦌` such that `δ 1 ≫ x₀₁ = δ 1 ≫ x₀₂`, `δ 0 ≫ x₀₁ = δ 1 ≫ x₁₂`, and `x₀₁ ≫ p = const b`.
Here `δ` denotes `stdSimplex.δ`. No base triangle is given: the proof chooses the degenerate
`2`-simplex `stdSimplex.σ 0 ≫ x₀₂ ≫ p` of `Y`.
