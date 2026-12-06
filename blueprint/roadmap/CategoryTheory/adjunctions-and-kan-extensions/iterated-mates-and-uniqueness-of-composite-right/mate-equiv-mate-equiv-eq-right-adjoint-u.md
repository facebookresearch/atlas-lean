# Mate Equiv mate Equiv eq right Adjoint Uniq hom

For an invertible `theta : L₂ ⋙ M ≅ K ⋙ L₁`, the two iterated mates satisfy
`mateEquiv adj₁ adj₂ (mateEquiv adjG adjH theta.hom) =
((adjG.comp adj₁).rightAdjointUniq ((adj₂.comp adjH).ofNatIsoLeft theta)).hom`.
This is an equality of natural transformations `R₁ ⋙ G ⟶ H ⋙ R₂`.
