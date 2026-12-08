# Pullback Comp hom app fst fst

For composable `f : X ⟶ Y`, `g : Y ⟶ Z` and `E : Over Z`, the canonical compositor
`c := ((Over.pullbackComp f g).hom.app E).left` satisfies
`c ≫ pullback.fst (pullback.snd E.hom g) f ≫ pullback.fst E.hom g =
pullback.fst E.hom (f ≫ g)`. All three pullback presentations are limit-chosen.
