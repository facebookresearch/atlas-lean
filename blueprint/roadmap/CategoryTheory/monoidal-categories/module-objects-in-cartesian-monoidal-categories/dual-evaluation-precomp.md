# Dual Evaluation precomp

For `h : M ⟶ N` and `a : P ⟶ dual R N`, evaluation through the actual dual-functor map
satisfies:
`(M.X ◁ (a ≫ (dualFunctor R).map h.op)) ≫ evaluation M (regular R) = (h.hom ⊗ₘ a) ≫
evaluation N (regular R)`.
