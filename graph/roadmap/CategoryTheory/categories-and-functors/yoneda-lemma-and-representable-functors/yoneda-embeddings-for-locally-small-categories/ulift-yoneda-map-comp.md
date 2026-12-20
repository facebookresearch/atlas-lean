# Ulift Yoneda Map comp

For `F : C ⥤ D`, `G : D ⥤ E` and `X : C`, with values in `Type (max v₁ v₂ v₃ w)`,
`uliftYonedaMap (F ⋙ G) X =
uliftYonedaMap F X ≫ Functor.whiskerLeft F.op (uliftYonedaMap G (F.obj X))`.
