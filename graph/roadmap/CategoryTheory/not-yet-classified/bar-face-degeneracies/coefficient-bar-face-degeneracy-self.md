# Coefficient Bar face degeneracy self

For `i : Fin (n + 1)`, duplicating `i` and then deleting `i.castSucc`
is the identity in degree `n`:
`coefficientBarDegeneracy M i ≫ coefficientBarFace M i.castSucc = 𝟙 _`.
