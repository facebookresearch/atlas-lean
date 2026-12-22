# Comonad Comparison id app

For one adjunction `adj₁ : L₁ ⊣ R₁`, `G = 𝟭 A`, `H = 𝟭 B` and the identity square
`Iso.refl L₁ : 𝟭 A ⋙ L₁ ≅ L₁ ⋙ 𝟭 B`, every component of `comonadComparison adj₁ adj₁ (Iso.refl L₁)`
is the identity `𝟙 (L₁.obj (R₁.obj X))`.
