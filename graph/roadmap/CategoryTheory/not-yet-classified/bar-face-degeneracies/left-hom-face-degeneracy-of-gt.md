# Left Hom face degeneracy of gt

For `i : Fin (n + 2)`, `j : Fin (n + 1)`, `j.castSucc < i` and an
`(n + 1)`-chain `F`, duplicating `j.castSucc` then deleting `i.succ`, followed by
left-object transport along `SSet.δ_comp_σ_of_gt_apply hji F`, equals deleting `i` then
 duplicating `j`:
`(degeneracyLeftHom j.castSucc F ≫ faceLeftHom i.succ ((nerve C).σ j.castSucc F)) ≫ eqToHom _ =
faceLeftHom i F ≫ degeneracyLeftHom j ((nerve C).δ i F)`.
