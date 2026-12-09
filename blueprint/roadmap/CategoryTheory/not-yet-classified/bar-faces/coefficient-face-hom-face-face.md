# Coefficient Face Hom face Face

For `i,j : Fin (n + 2)`, `i ≤ j` and an `(n + 2)`-chain `F`,
applying `M` to the transported face-face endpoint equality gives
`(coefficientFaceHom M j.succ F ≫ coefficientFaceHom M i ((nerve C).δ j.succ F)) ≫
eqToHom _ = coefficientFaceHom M i.castSucc F ≫ coefficientFaceHom M j ((nerve C).δ i.castSucc F)`.
The transport is the image of `SSet.δ_comp_δ_apply hij F` under `K ↦ M.obj K.left`.
