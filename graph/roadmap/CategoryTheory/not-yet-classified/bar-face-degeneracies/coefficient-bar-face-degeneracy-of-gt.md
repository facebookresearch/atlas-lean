# Coefficient Bar face degeneracy of gt

For `i : Fin (n + 2)`, `j : Fin (n + 1)` with `j.castSucc < i`,
duplicating `j.castSucc` then deleting `i.succ` equals deleting `i` then duplicating `j`:
`coefficientBarDegeneracy M j.castSucc ≫ coefficientBarFace M i.succ =
coefficientBarFace M i ≫ coefficientBarDegeneracy M j`.
