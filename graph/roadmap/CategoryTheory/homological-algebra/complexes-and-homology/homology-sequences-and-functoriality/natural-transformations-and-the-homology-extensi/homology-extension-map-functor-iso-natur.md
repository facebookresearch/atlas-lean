# Homology Extension Map Functor Iso naturality τ₁

Let C,D be abelian, S a short exact sequence of c-complexes, F,G:C→D preserve
zero morphisms and finite limits and colimits, and k→i→j be shape arrows.
For τ:F⇒G put S_F=S.map(F.mapHomologicalComplex c), S_G=S.map(G.mapHomologicalComplex c)
with hS_F=hS.map_of_exact(F.mapHomologicalComplex c), hS_G defined using G, and
Ψ_τ=homologyExtensionSequenceMap(S.mapNatTrans(τ.mapHomologicalComplex c),hS_F,hS_G,k,i,j).
Here δ_S denotes hS.δ.
Writing e_F=connectingCokernelMapFunctorIso hS F k i and
e_G=connectingCokernelMapFunctorIso hS G k i, the left comparison equation is
τ.app(coker δ_S,k,i)≫e_G.hom = e_F.hom≫Ψ_τ.τ₁.
