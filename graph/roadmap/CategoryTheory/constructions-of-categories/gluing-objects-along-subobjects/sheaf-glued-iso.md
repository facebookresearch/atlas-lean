# Sheaf Glued Iso

For a site `J`, a category of values `A`, `D : GlueData (Sheaf J A)` and
`[HasWeakSheafify J A]`, let `P := D.mapGlueData (sheafToPresheaf J A)`. Given selected
multicoequalizers of `P.diagram` and `D.diagram`, this is the isomorphism
`(presheafToSheaf J A).obj P.glued ≅ D.glued` satisfying, for every chart `i`,
`(presheafToSheaf J A).map (P.ι i) ≫ hom = (sheafificationNatIso J A).inv.app (D.U i) ≫ D.ι i`
and `D.ι i ≫ inv = (sheafificationNatIso J A).hom.app (D.U i) ≫
(presheafToSheaf J A).map (P.ι i)`.
