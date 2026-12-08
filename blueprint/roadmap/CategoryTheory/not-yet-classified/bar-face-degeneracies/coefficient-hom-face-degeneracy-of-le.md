# Coefficient Hom face degeneracy of le

For `i : Fin (n + 2)`, `j : Fin (n + 1)`, `i ≤ j.castSucc` and an
`(n + 1)`-chain `F`, the coefficient paths for duplicating `j.succ` then deleting
`i.castSucc`, transported along `SSet.δ_comp_σ_of_le_apply hij F` on `K ↦ M.obj K.left`,
equal the paths for deleting `i` then duplicating `j`:
`(coefficientDegeneracyHom M j.succ F ≫ coefficientFaceHom M i.castSucc ((nerve C).σ j.succ F)) ≫
eqToHom _ = coefficientFaceHom M i F ≫ coefficientDegeneracyHom M j ((nerve C).δ i F)`.
