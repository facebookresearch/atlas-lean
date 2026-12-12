# Coefficient Bar face degeneracy of le

For `i : Fin (n + 2)`, `j : Fin (n + 1)` with `i ≤ j.castSucc`,
duplicating `j.succ` then deleting `i.castSucc` equals deleting `i` then duplicating `j`:
`coefficientBarDegeneracy M j.succ ≫ coefficientBarFace M i.castSucc =
coefficientBarFace M i ≫ coefficientBarDegeneracy M j`.
