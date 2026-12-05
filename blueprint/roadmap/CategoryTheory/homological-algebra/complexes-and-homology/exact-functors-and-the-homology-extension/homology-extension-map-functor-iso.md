# Homology Extension Map Functor Iso

Let C,D be abelian, S a short exact sequence of c-complexes in C, F:C→D
preserve zero morphisms and finite limits and colimits, and k→i→j be shape
arrows. Put S_F=S.map(F.mapHomologicalComplex c), E_S=hS.homologyExtensionSequence
k i j and E_F=hS_F.homologyExtensionSequence k i j. The comparison E_S.map F≅E_F
has left component connectingCokernelMapFunctorIso hS F k i, middle component
((mapHomologyFunctorIso i F).app S.X₂).inv, and right component
connectingKernelMapFunctorIso hS F i j.
