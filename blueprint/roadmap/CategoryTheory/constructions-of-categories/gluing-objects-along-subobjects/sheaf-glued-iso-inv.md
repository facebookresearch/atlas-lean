# Ι sheaf Glued Iso inv

For a site `J`, a value category `A`, `D : GlueData (Sheaf J A)`,
`[HasWeakSheafify J A]` and selected multicoequalizers of `D.diagram` and of
`P.diagram`, where `P := D.mapGlueData (sheafToPresheaf J A)`, every chart `i` satisfies
`D.ι i ≫ (D.sheafGluedIso J).inv =
(sheafificationNatIso J A).hom.app (D.U i) ≫ (presheafToSheaf J A).map (P.ι i)`.
