# Sheafified Restriction

For categories `C`, `D`, `A`, topologies `J` on `C` and `K` on `D`, and
`HasWeakSheafify J A`, the functor `Sheaf K A ⥤ Sheaf J A` sends `P` to
`(presheafToSheaf J A).obj (F.op ⋙ P.obj)` and `η : P ⟶ Q` to
`(presheafToSheaf J A).map (whiskerLeft F.op η.hom)`. It sends identities to identities and
composites to composites. No continuity or cocontinuity of `F` is assumed.
