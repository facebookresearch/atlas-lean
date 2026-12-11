# Pullback Associator

For composable `f,g,k`, the natural isomorphism
`Over.pullback (f ≫ (g ≫ k)) ≅ Over.pullback ((f ≫ g) ≫ k)` uses
`pullbackOfHomEqIso (Category.assoc f g k).symm`, retaining both limit-chosen pullback objects.
