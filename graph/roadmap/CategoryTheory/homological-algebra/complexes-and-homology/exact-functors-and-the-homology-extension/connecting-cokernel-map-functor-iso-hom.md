# Connecting Cokernel Map Functor Iso π hom

Let S be a short exact sequence of c-complexes in abelian C, F:C→D preserve
zero morphisms and finite limits and colimits, with D abelian, and i→j be a
shape arrow. Put S_F=S.map(F.mapHomologicalComplex c), e=connectingCokernelMapFunctorIso
hS F i j and a=(mapHomologyFunctorIso j F).app S.X₁. Then
F.map(cokernel.π δ_S,i,j)≫e.hom = a.inv≫cokernel.π δ_{S_F,i,j}.
