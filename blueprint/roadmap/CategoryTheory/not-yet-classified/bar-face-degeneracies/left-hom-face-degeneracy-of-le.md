# Left Hom face degeneracy of le

For `i : Fin (n + 2)`, `j : Fin (n + 1)`, `i ≤ j.castSucc` and an
`(n + 1)`-chain `F`, duplicating `j.succ` then deleting `i.castSucc`, followed by
left-object transport along `SSet.δ_comp_σ_of_le_apply hij F`, equals deleting `i` then
 duplicating `j`:
`(degeneracyLeftHom j.succ F ≫ faceLeftHom i.castSucc ((nerve C).σ j.succ F)) ≫ eqToHom _ =
faceLeftHom i F ≫ degeneracyLeftHom j ((nerve C).δ i F)`.
