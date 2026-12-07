# Hom Linear Map Family Equiv symm evaluation

For `f : LinearMapFamily W M N`, classification recovers the uncurried evaluation:
`(M.X ◁ (homLinearMapFamilyEquiv W M N).symm f) ≫ evaluation M N = MonoidalClosed.uncurry
f.hom`.
