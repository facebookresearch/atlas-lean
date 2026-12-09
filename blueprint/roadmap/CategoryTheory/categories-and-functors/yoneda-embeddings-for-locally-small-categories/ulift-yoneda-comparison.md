# Ulift Yoneda Comparison

For categories `C` and `D` with hom universes `v₁` and `v₂`, an arbitrary `F : C ⥤ D`
and independent universe `w`, this natural transformation has source
`uliftYoneda.{max v₂ w}` and target the restriction along `F.op` of
`F ⋙ uliftYoneda.{max v₁ w}`, both valued in `Type (max v₁ v₂ w)`.
At represented object `X` and probe `Y`, it sends `ULift.up (f : Y ⟶ X)` to
`ULift.up (F.map f)`. Naturality in the probe is compatibility with precomposition;
naturality in the represented object is compatibility with postcomposition.
