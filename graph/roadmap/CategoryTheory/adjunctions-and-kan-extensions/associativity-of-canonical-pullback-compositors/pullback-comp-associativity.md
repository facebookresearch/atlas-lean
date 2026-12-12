# Pullback Comp associativity

For composable `f,g,k` and `Z` over their final codomain, the canonical compositors satisfy
`(Over.pullbackComp f (g ≫ k)).hom.app Z ≫
(Over.pullback f).map ((Over.pullbackComp g k).hom.app Z) =
(pullbackAssociator f g k).hom.app Z ≫ (Over.pullbackComp (f ≫ g) k).hom.app Z ≫
(Over.pullbackComp f g).hom.app ((Over.pullback k).obj Z)`.
Every pullback object and compositor here is Mathlib's limit-chosen one.
