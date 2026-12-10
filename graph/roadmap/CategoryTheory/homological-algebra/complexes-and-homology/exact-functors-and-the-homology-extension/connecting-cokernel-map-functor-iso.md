# Connecting Cokernel Map Functor Iso

Let C,D be abelian, S a short exact sequence of c-complexes in C and i→j
a shape arrow. Let F:C→D preserve zero morphisms, finite limits and finite
colimits, and write S_F=S.map(F.mapHomologicalComplex c). The isomorphism
F(coker δ_S,i,j) ≅ coker δ_{S_F,i,j} first applies PreservesCokernel.iso F δ_S.
It then applies cokernel.mapIso induced by e₃.inv and e₁.inv, where
e₃=(HomologicalComplex.mapHomologyFunctorIso i F).app S.X₃ and
e₁=(HomologicalComplex.mapHomologyFunctorIso j F).app S.X₁.
