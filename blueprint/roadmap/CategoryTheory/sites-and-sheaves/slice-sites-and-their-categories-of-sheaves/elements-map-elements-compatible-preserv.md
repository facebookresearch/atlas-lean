# Elements map Elements compatible Preserving

For `p : B ⟶ A`, the functor `G = (NatTrans.mapElements p).op : B.Elementsᵒᵖ ⥤ A.Elementsᵒᵖ`
is compatible-preserving for `J.elements A`, for sheaves of types in any universe `t`: for a sheaf
`F` for `J.elements A` and a compatible family `x` of sections of `G.op ⋙ F.obj` on a presieve `T`
of `B.Elementsᵒᵖ`, arrows `g₁, g₂` in `T` and arrows `f₁, f₂` of `A.Elementsᵒᵖ` with
`f₁ ≫ G.map g₁ = f₂ ≫ G.map g₂`, the restrictions of `x g₁` along `f₁` and of `x g₂` along `f₂`
agree.
