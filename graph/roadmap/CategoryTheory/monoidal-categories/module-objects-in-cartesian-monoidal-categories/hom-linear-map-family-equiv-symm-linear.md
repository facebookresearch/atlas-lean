# Hom Linear Map Family Equiv symm linear Map Family Congr Equiv

For `e : M ≅ M'`, `d : N ≅ N'` and `a : LinearMapFamily W M N`, the coordinate-change
classifier satisfies:
`(homLinearMapFamilyEquiv W M' N').symm (linearMapFamilyCongrEquiv W e d a) =
(homLinearMapFamilyEquiv W M N).symm a ≫ (linearHomCongrIso e d).hom`.
