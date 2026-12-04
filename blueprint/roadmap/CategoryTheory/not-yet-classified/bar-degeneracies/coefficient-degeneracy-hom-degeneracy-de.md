# Coefficient Degeneracy Hom degeneracy Degeneracy

For `i,j : Fin (n + 1)`, `i ≤ j` and an `n`-chain `F`,
the coefficient images of the transported degeneracy paths satisfy
`(coefficientDegeneracyHom M j F ≫ coefficientDegeneracyHom M i.castSucc ((nerve C).σ j F)) ≫
eqToHom _ = coefficientDegeneracyHom M i F ≫ coefficientDegeneracyHom M j.succ ((nerve C).σ i F)`.
The transport is induced by `SSet.σ_comp_σ_apply hij F` on `K ↦ M.obj K.left`.
