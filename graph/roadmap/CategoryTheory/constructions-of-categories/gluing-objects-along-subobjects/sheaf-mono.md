# Sheaf ι mono

For a site `J` on `C : Type u` with `[Category.{v} C]`,
`D : GlueData (Sheaf J (Type (max u w)))`, `[HasSheafify J (Type (max u w))]`
and the selected `[HasMulticoequalizer D.diagram]`, each chart map
`D.ι i : D.U i ⟶ D.glued` is monic, without subcanonicity.
