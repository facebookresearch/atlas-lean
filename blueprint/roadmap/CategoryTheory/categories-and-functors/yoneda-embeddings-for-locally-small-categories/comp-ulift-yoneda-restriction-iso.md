# Comp Ulift Yoneda Restriction Iso

For `hF : F.FullyFaithful`, the natural isomorphism
`F ⋙ uliftYoneda.{max v₁ w} ⋙ (whiskeringLeft Cᵒᵖ Dᵒᵖ (Type (max v₁ v₂ w))).obj F.op ≅
uliftYoneda.{max v₂ w}` sends `ULift.up g`, for `g : F.obj Y ⟶ F.obj X`, forward to
`ULift.up (hF.preimage g)`. Its inverse is `F.uliftYonedaComparison`, sending `ULift.up f` to
`ULift.up (F.map f)`.
