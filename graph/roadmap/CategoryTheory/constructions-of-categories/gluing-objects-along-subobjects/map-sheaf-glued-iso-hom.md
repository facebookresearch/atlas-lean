# Map ι sheaf Glued Iso hom

For a site `J`, a value category `A`, `D : GlueData (Sheaf J A)`,
`[HasWeakSheafify J A]` and selected multicoequalizers of `D.diagram` and of
`P.diagram`, where `P := D.mapGlueData (sheafToPresheaf J A)`, every chart `i` satisfies
`(presheafToSheaf J A).map (P.ι i) ≫ (D.sheafGluedIso J).hom =
(sheafificationNatIso J A).inv.app (D.U i) ≫ D.ι i`.
