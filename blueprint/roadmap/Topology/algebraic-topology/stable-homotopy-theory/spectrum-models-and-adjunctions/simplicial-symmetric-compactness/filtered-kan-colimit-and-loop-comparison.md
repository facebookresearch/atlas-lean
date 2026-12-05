# Filtered Kan colimits and loops

For a small ordinary filtered diagram of pointed Kan complexes $K_j$, its
ordinary simplicial colimit $K$ is Kan and represents its colimit in pointed
spaces. For the simplicial circle $S^1=Δ[1]/∂Δ[1]$, the comparison
$\olim_j \operatorname{Map}_*(S^1,K_j)\to\operatorname{Map}_*(S^1,K)$
is an isomorphism of simplicial sets. Components and homotopy groups at
compatible basepoints commute with this colimit.

## Proof sketch

Finite horns give fillers at a common stage, so $K$ is Kan. For the
colimit assertion, reindex by the cofinal filtered poset of finite
subdiagrams with a final vertex in the proof of HTT 5.3.1.16. Counting
nondegenerate simplices makes this a direct poset. Since both index
categories are ordinary, the cofinal functor also preserves ordinary
colimits: its comma categories have nonempty connected nerves. In the
pointed Kan–Quillen model a direct cofibrant replacement has objectwise
trivial Kan fibrations, and their ordinary filtered colimit is still
trivial. The direct colimit comparison therefore calculates the colimit
in the pointed localization. The underlying comparison also holds in
spaces: the filtered index has contractible nerve, so the colimit of
the constant basepoint is the point.

Finite presentability of $S^1\wedgeΔ[m]_+$ gives the loop
comparison in each simplicial degree $m$. Testing with finite spheres
and their finite cylinders factors both maps and homotopies through a
common stage. For arbitrary basepoints in the colimit one first chooses
a vertex representative and works over that stage. For components use
vertices and finite zigzags of edges.

## Depends on

- [Pointed simplicial sets](../../../../not-yet-classified/basic/pointed-sset.md)
- [Kan complex](../../../../simplicial-homotopy-theory/kan-quasi-category-foundations/kan-complex.md)

## Proof depends on

- [Finite pointed simplicial sets are finitely presentable](finite-pointed-simplicial-presentability.md)
- [Filtered colimits preserve trivial Kan fibrations](filtered-colimits-of-trivial-kan-fibrations.md)
- [A cofinal filtered-poset model](../../../../../CategoryTheory/accessible-and-presentable-categories/infinity-categories/accessibility-and-ind-categories/filtered-poset-cofinal-model.md)
- [Cofinal reindexing preserves infinity-categorical colimits](../../../../../CategoryTheory/adjunctions-and-kan-extensions/infinity-kan-extensions/cofinality-colimit-invariance.md)
- [Derived direct colimits compute infinity-colimits](../../../../homotopical-algebra/model-category-development/direct-diagrams-and-localization/direct-derived-colimit-is-infinity-colimit.md)

## Expansion

Construct the pointed filtered Kan colimit and compare its loop and homotopy tests.

## Sources

- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, PUP (2009), corrected author edition 2 August 2012 — [published source](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Proposition 5.3.1.16; Proposition 5.3.3.3.
- Hovey, Shipley and Smith, Symmetric spectra, Journal of the American Mathematical Society 13 (2000),149–208 — [published source](https://doi.org/10.1090/S0894-0347-99-00320-3), Finite sphere/cylinder argument in Lemma 4.2.14, pp 189–190.
- Mark Hovey, Model Categories, Mathematical Surveys and Monographs 63, AMS (1999) — [published source](https://doi.org/10.1090/surv/063), Theorem 3.6.5 and Corollary 3.6.6 for the complete Kan–Quillen models; Theorem 3.6.7 for realization.
