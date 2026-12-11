# Dagger Bidual Iso

For `D : Cᵒᵖ ⥤ C` and natural `δ`, write `T = daggerFunctor D δ`.
The natural isomorphism `𝟭 (HermitianObject D δ) ≅ T.rightOp ⋙ T` has
`hom.app X = 𝟙 X` and `inv.app X = 𝟙 X`. Naturality is the equation
`f ≫ 𝟙 Y = 𝟙 X ≫ f.dagger.dagger`. Forward and inverse components compose to identities.
