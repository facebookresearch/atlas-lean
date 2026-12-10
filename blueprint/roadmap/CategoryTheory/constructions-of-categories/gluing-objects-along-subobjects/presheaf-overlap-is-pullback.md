# Presheaf overlap is Pullback

For `C : Type u` with `[Category.{v} C]`,
`D : GlueData (Cᵒᵖ ⥤ Type (max u w))` and the selected
`[HasMulticoequalizer D.diagram]`, the square with vertex `D.V (i, j)` and legs
`D.f i j`, `D.t i j ≫ D.f j i`, `D.ι i` and `D.ι j` is a pullback.
