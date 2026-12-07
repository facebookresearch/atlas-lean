# Over Pullback Elements Iso comp

Composition law: for `b : E ⟶ D` and `a : D ⟶ A`, the image of
`(Over.pullbackComp b a).hom.app M` followed by the component of `overPullbackElementsIso b` at
`(Over.pullback a).obj M`, by the reindexing along `(NatTrans.mapElements b.hom).op` of the
component of `overPullbackElementsIso a` at `M` and by Mathlib's composition isomorphism
`Functor.sheafPushforwardContinuousComp`, is the component of `overPullbackElementsIso (b ≫ a)`
at `M`.
