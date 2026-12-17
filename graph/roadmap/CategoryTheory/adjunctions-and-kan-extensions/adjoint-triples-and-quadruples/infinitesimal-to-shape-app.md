# Infinitesimal To Shape app

The component of `infinitesimalToShape a aR aA p` at `X` is
`I.map (aR.unit.app (U.obj X)) ≫ (D ⋙ I).map (p.hom.app X) ≫
(discreteComparison a aR aA p).hom.app (P'.obj X)`.
