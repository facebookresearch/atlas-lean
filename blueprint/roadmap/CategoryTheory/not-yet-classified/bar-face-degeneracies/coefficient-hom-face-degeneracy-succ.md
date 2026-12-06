# Coefficient Hom face degeneracy succ

For `i : Fin (n + 1)` and an `n`-chain `F`, the coefficient paths for
 duplicating `i` and deleting `i.succ`, followed by the coefficient transport induced
by `SSet.δ_comp_σ_succ_apply i F`, give the identity:
`(coefficientDegeneracyHom M i F ≫ coefficientFaceHom M i.succ ((nerve C).σ i F)) ≫
eqToHom _ = 𝟙 (M.obj F.left)`.
