# Hermitian Object

For a category `C`, functor `D : Cᵒᵖ ⥤ C` and natural map
`δ : 𝟭 C ⟶ D.rightOp ⋙ D`, a Hermitian object has a form
`h : X ⟶ D.obj (op X)` satisfying `δ.app X ≫ D.map h.op = h`.
The form and the bidual map need not be invertible or monic.
