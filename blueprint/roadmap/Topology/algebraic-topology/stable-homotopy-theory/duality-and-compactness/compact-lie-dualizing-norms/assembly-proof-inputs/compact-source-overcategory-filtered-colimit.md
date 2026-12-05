# Compact-source slices commute with filtered colimits

For a U-small filtered infinity-category J and X:J→C_S, put X_infinity=colim_J X_j. The canonical functor colim_(j in J)(A_S/X_j)→A_S/X_infinity is an equivalence in the infinity-category of categories, with the colimit interpreted using the classified right-fibration/category-of-elements construction over A_S. The comparison retains every coherent morphism and higher simplex, not just a factorization of individual arrows.

## Proof sketch

Restricted Yoneda sends X_j to the presheaf c↦Map_C_S(c,X_j). Compactness gives an equivalence of presheaves colim_j Map_C_S(c,X_j)≃Map_C_S(c,X_infinity), pointwise on every compact c. Their categories of elements are the compact-source slices. In a filtered diagram, the infinity-colimit of these element categories is classified by the filtered pointwise presheaf colimit: any finite coherent simplex factors at a common stage and two such representatives agree at a later stage; the finite-limit/filtered-colimit interchange supplies compatibility of all boundaries. This is the categorical equality used explicitly in NS I.4.1(iii). The published HTT Proposition 5.3.5.3 proof realizes this filtered presheaf diagram in the contravariant model category of right fibrations over A_S: first replace J by a cofinal filtered poset (5.3.1.16), rectify its coherent diagram (4.2.4.4), and use that contravariant equivalences are stable under filtered colimits. Thus the ordinary filtered colimit over A_S computes the homotopy colimit. Filtered colimits of the underlying quasi-categories compute their categorical filtered colimit; all horn and finite-boundary data occur at some common stage.

## Depends on

- [The compact-source overcategory](compact-source-overcategory.md)
- [Kappa-filtered infinity-category](../../../../../../CategoryTheory/accessible-and-presentable-categories/infinity-categories/accessibility-and-ind-categories/kappa-filtered-infinity-category.md)
- [Colimit in an infinity-category](../../../../../../CategoryTheory/higher-categories/infinity-category-theory/limits-and-kan-extensions/infinity-colimit.md)

## Proof depends on

- [Higher Yoneda evaluation for arbitrary presheaves](../../../../../../CategoryTheory/higher-categories/infinity-category-theory/yoneda-and-presheaves/infinity-yoneda-evaluation.md)
- [A cofinal filtered-poset model](../../../../../../CategoryTheory/accessible-and-presentable-categories/infinity-categories/accessibility-and-ind-categories/filtered-poset-cofinal-model.md)
- [The compact-source overcategory is filtered](compact-source-overcategory-is-filtered.md)
- [Right fibrations classify contravariant space-valued diagrams](../../../../../../CategoryTheory/higher-categories/infinity-category-theory/functors-and-equivalences/fibrations-and-straightening/right-fibration-classification.md)
- [Filtered colimits and small limits of spaces](../../../../../../CategoryTheory/limits-and-colimits/infinity-categorical-limits/filtered-colimits-small-limits-spaces.md)
- [Colimits in functor infinity-categories are pointwise](../../../../../../CategoryTheory/higher-categories/infinity-category-theory/limits-and-kan-extensions/pointwise-functor-colimits.md)

## Expansion

1. Identify the restricted Yoneda presheaf of a filtered colimit with
   the pointwise filtered colimit of restricted Yoneda presheaves.
2. After cofinal poset reindexing and rectification, prove the stability
   of right fibrations and contravariant equivalences under the filtered
   colimits used to compute this diagram over the compact skeleton.
3. Compare the total quasi-categories with the categorical colimit and
   identify the canonical map over the compact skeleton, including its
   finite simplex and boundary compatibilities.

## Sources

- Thomas Nikolaus and Peter Scholze, On topological cyclic homology, Acta Mathematica 221 (2018), 203–409 — [checked edition](https://doi.org/10.4310/ACTA.2018.v221.n2.a1), Theorem I.4.1(iii) proof, displayed (Sp^S)^omega_{/X}=colim_i (Sp^S)^omega_{/X_i}, author p. 28.
- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton University Press (2009), corrected author edition of 2 August 2012 — [checked edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Proposition 5.3.5.3 and its contravariant-model filtered-colimit proof, pp. 399–400; Proposition 5.3.1.16 and proof, pp. 382–383; Propositions 4.2.4.4 and 4.2.4.1 used there; Proposition 4.2.3.8 and Corollary 4.2.3.10 cited by NS.
