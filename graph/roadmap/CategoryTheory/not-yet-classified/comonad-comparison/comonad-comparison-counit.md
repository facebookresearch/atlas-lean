# Comonad Comparison counit

For `α : G ⋙ L₂ ≅ L₁ ⋙ H`, the comparison respects the counits of the two comonads:
`(comonadComparison adj₁ adj₂ α).app X ≫ adj₂.toComonad.ε.app (H.obj X) =
H.map (adj₁.toComonad.ε.app X)` for every `X : B`.
