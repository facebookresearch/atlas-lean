# Homology Extension Map Functor Iso naturality transformation

Let C,D be abelian, S a short exact sequence of c-complexes, F,G:C→D preserve
zero morphisms and finite limits and colimits, and k→i→j be shape arrows.
For τ:F⇒G put S_F=S.map(F.mapHomologicalComplex c), S_G=S.map(G.mapHomologicalComplex c)
with hS_F=hS.map_of_exact(F.mapHomologicalComplex c), hS_G defined using G, and
Ψ_τ=homologyExtensionSequenceMap(S.mapNatTrans(τ.mapHomologicalComplex c),hS_F,hS_G,k,i,j).
Here δ_S denotes hS.δ.
Put E_S=hS.homologyExtensionSequence k i j and
e_F=homologyExtensionMapFunctorIso hS F k i j, e_G=homologyExtensionMapFunctorIso hS G k i j.
Then E_S.mapNatTrans τ≫e_G.hom = e_F.hom≫Ψ_τ as morphisms of short complexes.
