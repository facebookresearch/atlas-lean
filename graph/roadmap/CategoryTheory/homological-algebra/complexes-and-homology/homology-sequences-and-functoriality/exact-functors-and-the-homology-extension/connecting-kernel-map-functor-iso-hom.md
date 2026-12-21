# Connecting Kernel Map Functor Iso hom ι

Let S be a short exact sequence of c-complexes in abelian C, F:C→D preserve
zero morphisms and finite limits and colimits, with D abelian, and i→j be a
shape arrow. Put S_F=S.map(F.mapHomologicalComplex c), e=connectingKernelMapFunctorIso
hS F i j and a=(mapHomologyFunctorIso i F).app S.X₃. Then
e.hom≫kernel.ι δ_{S_F,i,j} = F.map(kernel.ι δ_S,i,j)≫a.inv.
