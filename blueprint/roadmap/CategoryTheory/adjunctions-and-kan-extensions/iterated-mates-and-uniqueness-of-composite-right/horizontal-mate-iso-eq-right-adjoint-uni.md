# Horizontal Mate Iso eq right Adjoint Uniq

The isomorphisms from `R₁ ⋙ G` to `H ⋙ R₂` satisfy
`S.horizontalMateIso adj₁ adj₂ =
(adjG.comp adj₁).rightAdjointUniq ((adj₂.comp adjH).ofNatIsoLeft S.left)`.
The right-hand adjunction is transported along the actual invertible cell `S.left`.
