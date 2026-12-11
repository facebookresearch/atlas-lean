# Dagger Equivalence

For `D : Cᵒᵖ ⥤ C` and natural `δ : 𝟭 C ⟶ D.rightOp ⋙ D`, the anti-equivalence
`(HermitianObject D δ)ᵒᵖ ≌ HermitianObject D δ` has forward functor
`T = daggerFunctor D δ` and inverse `T.rightOp`. It sends `f.op` forward to `f.dagger`
and sends `f` backward to `f.dagger.op`. Both forward and inverse components of its
unit and counit are identities; they satisfy the equivalence triangle identities.
No invertibility or triangle identity is assumed for the ambient `δ`.
