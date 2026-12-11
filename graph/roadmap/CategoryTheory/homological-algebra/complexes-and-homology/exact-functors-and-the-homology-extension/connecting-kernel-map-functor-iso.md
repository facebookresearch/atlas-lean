# Connecting Kernel Map Functor Iso

Let C,D be abelian, S a short exact sequence of c-complexes in C and i→j
a shape arrow. Let F:C→D preserve zero morphisms and finite limits and
colimits, and put S_F=S.map(F.mapHomologicalComplex c). The comparison
F(ker δ_S,i,j) ≅ ker δ_{S_F,i,j} first applies PreservesKernel.iso F δ_S.
It then applies kernel.mapIso induced by e₃.inv and e₁.inv, where
e₃=(HomologicalComplex.mapHomologyFunctorIso i F).app S.X₃ and
e₁=(HomologicalComplex.mapHomologyFunctorIso j F).app S.X₁.
The connecting-map square commutes with these inverse morphisms.
