# Left Hom face degeneracy self

For `i : Fin (n + 1)` and an `n`-chain `F`, duplicating `i` and then
 deleting `i.castSucc` gives the identity on `F.left` after left-object transport along
`SSet.δ_comp_σ_self_apply i F`:
`(degeneracyLeftHom i F ≫ faceLeftHom i.castSucc ((nerve C).σ i F)) ≫ eqToHom _ = 𝟙 F.left`.
