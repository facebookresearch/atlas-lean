# Coefficient Hom face degeneracy of gt

For `i : Fin (n + 2)`, `j : Fin (n + 1)`, `j.castSucc < i` and an
`(n + 1)`-chain `F`, the coefficient paths for duplicating `j.castSucc` then deleting
`i.succ`, transported along `SSet.δ_comp_σ_of_gt_apply hji F` on `K ↦ M.obj K.left`,
equal those for deleting `i` then duplicating `j`:
`(coefficientDegeneracyHom M j.castSucc F ≫ coefficientFaceHom M i.succ ((nerve C).σ j.castSucc F)) ≫
eqToHom _ = coefficientFaceHom M i F ≫ coefficientDegeneracyHom M j ((nerve C).δ i F)`.
