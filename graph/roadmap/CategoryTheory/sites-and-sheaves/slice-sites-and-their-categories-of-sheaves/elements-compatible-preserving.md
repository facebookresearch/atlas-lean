# Elements π compatible Preserving

The projection `(Functor.Elements.π A).leftOp : A.Elementsᵒᵖ ⥤ C` is compatible-preserving for
`J`, for sheaves of types in any universe `t`: for a sheaf `F` for `J` and a compatible family `x`
of sections of `(π A).leftOp.op ⋙ F.obj` on a presieve `T` of `A.Elementsᵒᵖ`, arrows `g₁, g₂` in
`T` and arrows `f₁, f₂` of `C` with `f₁ ≫ (π A).leftOp.map g₁ = f₂ ≫ (π A).leftOp.map g₂`, the
restrictions of `x g₁` along `f₁` and of `x g₂` along `f₂` agree.
