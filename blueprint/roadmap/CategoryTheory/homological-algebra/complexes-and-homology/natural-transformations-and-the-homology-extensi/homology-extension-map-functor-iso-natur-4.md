# Homology Extension Map Functor Iso naturality transformation comp

Let C,D be abelian, S a short exact sequence of c-complexes, F,G,H:C→D
preserve zero morphisms and finite limits and colimits, and k→i→j be shape
arrows. For τ:F⇒G and σ:G⇒H put E_S=hS.homologyExtensionSequence k i j and
e_F=homologyExtensionMapFunctorIso hS F k i j, e_H=homologyExtensionMapFunctorIso hS H k i j.
Write S_F=S.map(F.mapHomologicalComplex c), and define S_G,S_H using G,H.
Their proofs are hS_F=hS.map_of_exact(F.mapHomologicalComplex c), and similarly for G,H.
Let Ψ_τ and Ψ_σ be
homologyExtensionSequenceMap of S.mapNatTrans(τ.mapHomologicalComplex c) and
S.mapNatTrans(σ.mapHomologicalComplex c), with their mapped short-exact proofs.
The composition equation is E_S.mapNatTrans(τ≫σ)≫e_H.hom = e_F.hom≫(Ψ_τ≫Ψ_σ).
