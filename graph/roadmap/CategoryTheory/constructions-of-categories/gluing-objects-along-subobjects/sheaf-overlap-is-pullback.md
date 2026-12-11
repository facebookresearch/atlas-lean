# Sheaf overlap is Pullback

For a site `J` on `C : Type u` with `[Category.{v} C]`,
`D : GlueData (Sheaf J (Type (max u w)))`, `[HasSheafify J (Type (max u w))]`
and the selected `[HasMulticoequalizer D.diagram]`, the square with vertex
`D.V (i, j)` and legs `D.f i j`, `D.t i j ≫ D.f j i`, `D.ι i`, `D.ι j` is a
pullback. No subcanonical hypothesis is required.
