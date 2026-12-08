# Filtered Kan colimits and loops

Let $(K_j)_{j\in J}$ be a diagram of pointed Kan complexes indexed by a small ordinary filtered category. Its ordinary simplicial colimit $K$ is Kan and represents the colimit in pointed spaces. For the simplicial circle $S^1=\Delta[1]/\partial\Delta[1]$, the comparison
$\operatorname*{colim}_{j\in J}\operatorname{Map}_*(S^1,K_j)\longrightarrow\operatorname{Map}_*(S^1,K)$
is an isomorphism of simplicial sets. Components and homotopy groups at compatible basepoints commute with the colimit.

## Proof sketch

The Kan condition commutes with filtered colimits by the finite-horn lifting test. The comparison of function complexes is degreewise: in degree $m$ use finite presentability of $S^1\wedge\Delta[m]_+$. The analogous finite pointed sphere and cylinder tests give the equality and factorization of homotopy classes at the filtered colimit; the component assertion uses vertices and finite zigzags of edges. To use a different basepoint of $K$, represent it by a vertex at a stage and use the cofinal category of arrows out of that stage.

For the colimit in pointed spaces, reindex along the cofinal filtered poset of finite simplicial subdiagrams with a final vertex in the proof of HTT Proposition 5.3.1.16 (applied after the auxiliary product with the nerve of an indiscrete category). The degree given by the number of nondegenerate simplices makes this a direct category. Cofinality preserves both ordinary and infinity-categorical colimits here: for the ordinary case the corresponding comma categories have nonempty connected nerves. In the direct diagram model for pointed simplicial sets, a cofibrant replacement maps to the original diagram by objectwise trivial Kan fibrations. Its ordinary filtered colimit is again a trivial Kan fibration to $K$. The derived direct-colimit formula identifies the colimit of the replacement with the pointed infinity-categorical colimit, hence so does $K$.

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

- D.-C. Cisinski, *Higher Categories and Homotopical Algebra*, Cambridge University Press (2019), [corrected author edition, 30 July 2026](https://cisinski.app.uni-regensburg.de/CatLR.pdf), Corollary 1.3.12, Lemma 3.1.24, and the Kan-complex part of the proof of Corollary 3.9.8, pp. 134–135, for filtered colimits, finite-source pointed function complexes, components and homotopy groups; Theorem 7.9.8 and Remark 7.9.10 (dual) for localized diagram colimits.
- J. Lurie, *Higher Topos Theory*, Princeton University Press (2009), [corrected author edition, 2 August 2012](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Proposition 5.3.1.16 and proof, for the cofinal filtered-poset construction.
- M. Hovey, *Model Categories*, Mathematical Surveys and Monographs 63, AMS (1999), [published edition](https://doi.org/10.1090/surv/063), Theorem 3.6.5 and Corollary 3.6.6 for the simplicial-set and pointed models; Theorem 5.1.3 and Corollary 5.1.6 for the direct diagram model and colimit.
