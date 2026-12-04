# Dual Composite Evaluation

For `h : M ⟶ N`, `a : P ⟶ dual R N` and `c : P ⟶ dual R M`, assume
`hc : c = a ≫ (dualFunctor R).map h.op`. Then the complete evaluation diagram is:
`(M.X ◁ c) ≫ evaluation M (regular R) = (h.hom ⊗ₘ a) ≫ evaluation N (regular R)`.

This form of `dualEvaluation_precomp` uses the factorization `hc` to name the canonical
composite as `c`.
