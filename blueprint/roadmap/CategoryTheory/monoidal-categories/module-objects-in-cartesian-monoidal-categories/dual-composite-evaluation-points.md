# Dual Composite Evaluation points

For `h : M ⟶ N`, `a : P ⟶ dual R N` and `c : P ⟶ dual R M`, assume
`hc : c = a ≫ (dualFunctor R).map h.op`. For `v : A ⟶ M.X` and `d : A ⟶ P`, the
complete-family equation is:
`evaluationPoints M (regular R) v (d ≫ c) = evaluationPoints N (regular R) (v ≫ h.hom) (d ≫
a)`.

The factorization `hc` reduces this form to `evaluationPoints_precomp h (regular R)` applied
to the family `d ≫ a`.
