# Embedded Flat Counit comp counit

`embeddedFlatCounit b bR` followed by the counit `b.counit` of the comonad of `b` is the
counit of the composite adjunction:
`embeddedFlatCounit b bR ≫ b.toComonad.ε = (bR.comp b).toComonad.ε`.
