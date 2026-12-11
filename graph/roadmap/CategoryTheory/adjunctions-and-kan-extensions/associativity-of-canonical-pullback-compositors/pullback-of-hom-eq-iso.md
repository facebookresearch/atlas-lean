# Pullback Of Hom Eq Iso

For `h : f = g`, the natural isomorphism `Over.pullback f ≅ Over.pullback g` has underlying
component `pullback.congrHom rfl h : pullback E.hom f ≅ pullback E.hom g` at `E : Over B`.
These are the actual limit-chosen pullback objects, with the first leg `E.hom` unchanged.
