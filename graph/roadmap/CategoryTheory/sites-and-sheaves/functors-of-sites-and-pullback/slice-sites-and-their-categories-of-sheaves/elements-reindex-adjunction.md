# Elements Reindex Adjunction

For `a : D ⟶ A` in `Sheaf J (Type w)`, the adjunction whose right adjoint is the reindexing
`(NatTrans.mapElements a.hom).op.sheafPushforwardContinuous (Type w) _ _` and whose left adjoint is
`(overEquivElements D).inverse ⋙ Over.map a ⋙ (overEquivElements A).functor`: a sheaf `F` on the
site of elements of `D` goes to the fibers over the elements of `A` of the total sheaf of `F` mapped
to `A` by `a`. It is obtained from `Over.mapPullbackAdj a` through the two equivalences and
`overPullbackElementsIso a`.
