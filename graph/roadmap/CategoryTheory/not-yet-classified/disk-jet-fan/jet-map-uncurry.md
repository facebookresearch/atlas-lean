# Jet Map uncurry

Uncurrying after `jetMap f` is precomposition with `diskMap f`: for
`j : S ⟶ (jetBundle E).obj G`,
`((diskJetAdjunction D).homEquiv S G).symm (j ≫ (jetMap f).app G) =
(diskMap f).app S ≫ ((diskJetAdjunction E).homEquiv S G).symm j`.
