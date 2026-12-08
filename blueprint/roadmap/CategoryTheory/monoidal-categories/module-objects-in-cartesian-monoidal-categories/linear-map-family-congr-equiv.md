# Linear Map Family Congr Equiv

For `e : M ≅ M'` and `d : N ≅ N'`, the equivalence
`LinearMapFamily W M N ≃ LinearMapFamily W M' N'` sends `a` to
`(a.sourcePrecomp e.inv).targetPostcomp d.hom`; its inverse sends `a` to
`(a.targetPostcomp d.inv).sourcePrecomp e.hom`.
