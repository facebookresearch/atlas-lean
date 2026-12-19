# Face Left Hom face Left Hom

For `i,j : Fin (n + 2)` with `i ≤ j` and an `(n + 2)`-chain `F`,
the left-endpoint arrows for deleting `j.succ` then `i`, followed by transport along
`SSet.δ_comp_δ_apply hij F`, equal those for deleting `i.castSucc` then `j`:
`(faceLeftHom j.succ F ≫ faceLeftHom i ((nerve C).δ j.succ F)) ≫ eqToHom _ =
faceLeftHom i.castSucc F ≫ faceLeftHom j ((nerve C).δ i.castSucc F)`.
The transport is induced by the equality of the two resulting chains on their left objects.
