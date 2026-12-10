# Dagger Functor

For `D : Cᵒᵖ ⥤ C` and natural `δ : 𝟭 C ⟶ D.rightOp ⋙ D`, the functor
`(HermitianObject D δ)ᵒᵖ ⥤ HermitianObject D δ` sends `op X` to `X` and `f.op` to
`f.dagger`, whose forward map is `f.adjoint` and whose adjoint is `f.hom`.
It sends identity arrows to identities, and sends `(f ≫ g).op` to `g.dagger ≫ f.dagger`.
No form monicity or invertibility of `δ` is assumed.
