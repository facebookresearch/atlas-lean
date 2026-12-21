# Evaluation Points dual Module Functor map

For a commutative internal ring `R` in a braided Cartesian closed category with equalizers,
for `f : M ⟶ N`, `v : A ⟶ M.X` and `d : A ⟶ dual R N`, the dual map satisfies
`evaluationPoints M (regular R) v (d ≫ ((dualModuleFunctor R).map f.op).hom)` equal to
`evaluationPoints N (regular R) (v ≫ f.hom) d`.
