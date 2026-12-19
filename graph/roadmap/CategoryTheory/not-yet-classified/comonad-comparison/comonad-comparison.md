# Comonad Comparison

For adjunctions `adj₁ : L₁ ⊣ R₁`, `adj₂ : L₂ ⊣ R₂` and a natural isomorphism
`α : G ⋙ L₂ ≅ L₁ ⋙ H`, the natural transformation
`(adj₁.toComonad : B ⥤ B) ⋙ H ⟶ H ⋙ (adj₂.toComonad : D ⥤ D)` whose component at `X : B` is
`α.inv.app (R₁.obj X) ≫ L₂.map ((mateEquiv adj₁ adj₂ α.hom).app X)`, a map
`H (L₁ (R₁ X)) ⟶ L₂ (R₂ (H X))`.
