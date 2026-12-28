# Finite unions of closed subschemes finite over the base

Let `f : X ⟶ S` be a morphism
of schemes locally of finite type, and let `i j : Z j ⟶ X`, for `j` in a finite index type `ι`, be
closed immersions (closed subschemes of `X`) with each `Z j` finite over `S` (`i j ≫ f` finite),
whose underlying sets cover `X`. Then `f` is finite. Separatedness and quasi-compactness of `f` are
not assumed: they follow from the cover, so the case of a separated morphism of finite type is a
special case.

Compare The Stacks Project, Lemma 29.42.9 (Tag 03GN), for the universal closedness of `f`, and
Lemma 30.21.1 (Tag 02OG), finite morphisms as the proper morphisms with finite fibres over a locally
Noetherian base; here the conclusion holds over any base, by
`AlgebraicGeometry.IsFinite.of_isProper_of_locallyQuasiFinite`.
