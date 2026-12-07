# Unit comp shape Comparison Iso

`(shapeComparisonIso a aR aA p).hom` carries the unit of `a.comp aR` to the unit of `aA`:
`(a.comp aR).toMonad.η ≫ (shapeComparisonIso a aR aA p).hom = aA.toMonad.η`.
