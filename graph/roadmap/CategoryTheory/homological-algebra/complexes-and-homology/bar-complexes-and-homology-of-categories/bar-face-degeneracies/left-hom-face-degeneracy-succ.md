# Left Hom face degeneracy succ

For `i : Fin (n + 1)` and an `n`-chain `F`, duplicating `i` and then
 deleting `i.succ` gives the identity on `F.left` after left-object transport along
`SSet.δ_comp_σ_succ_apply i F`:
`(degeneracyLeftHom i F ≫ faceLeftHom i.succ ((nerve C).σ i F)) ≫ eqToHom _ = 𝟙 F.left`.
