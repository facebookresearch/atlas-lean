# Roos Complex Functor

The functor taking `M` to the alternating-coface Roos complex and
`α : M ⟶ N` to the induced cochain map. In degree `n` this map is
`(roosMap α).app ⦋n⦌`, whose projected coefficient is `α.app (F.left.unop)` after the
source projection. It is `roosCosimplicialFunctor ⋙ AlgebraicTopology.alternatingCofaceMapComplex A`.
