# Degeneracy Left Hom degeneracy Left Hom

For `i,j : Fin (n + 1)` with `i ≤ j` and an `n`-chain `F`,
the left-endpoint arrows for duplicating `j` then `i.castSucc`, transported along
`SSet.σ_comp_σ_apply hij F`, equal those for duplicating `i` then `j.succ`:
`(degeneracyLeftHom j F ≫ degeneracyLeftHom i.castSucc ((nerve C).σ j F)) ≫ eqToHom _ =
degeneracyLeftHom i F ≫ degeneracyLeftHom j.succ ((nerve C).σ i F)`.
The transport acts on the left objects of the resulting `(n + 2)`-chains.
