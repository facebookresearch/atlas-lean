# Of Colimit Presentation

For a colimit presentation `P` of `X`, a diagram `E : J ⥤ C` with a colimit and natural
transformations `source target : E ⟶ P.diag`, the binary fan
`BinaryFan.mk (colimit.desc E (Cocone.mk X (source ≫ P.ι)))
(colimit.desc E (Cocone.mk X (target ≫ P.ι)))` with point `colimit E`.
