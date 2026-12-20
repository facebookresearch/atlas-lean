# Comonad Comparison comultiplication

For `α : G ⋙ L₂ ≅ L₁ ⋙ H`, the comparison respects the comultiplications of the two
comonads: writing `λ = comonadComparison adj₁ adj₂ α`, `T₁ = adj₁.toComonad` and
`T₂ = adj₂.toComonad`, for every `X : B`,
`λ.app X ≫ T₂.δ.app (H.obj X) = H.map (T₁.δ.app X) ≫ λ.app (T₁.obj X) ≫ T₂.map (λ.app X)`.
