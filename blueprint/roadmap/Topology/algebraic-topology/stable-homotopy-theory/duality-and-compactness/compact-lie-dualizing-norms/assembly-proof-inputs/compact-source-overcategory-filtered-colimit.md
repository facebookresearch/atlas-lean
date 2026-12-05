# Compact-source slices commute with filtered colimits

For a U-small filtered infinity-category J and X:J→C_S, put X_infinity=colim_J X_j. The canonical functor colim_(j in J)(A_S/X_j)→A_S/X_infinity is an equivalence in the infinity-category of categories, with the colimit interpreted using the classified right-fibration/category-of-elements construction over A_S. The comparison retains every coherent morphism and higher simplex, not just a factorization of individual arrows.

## Proof sketch

Restricted Yoneda sends X_j to the presheaf c↦Map_C_S(c,X_j). Compactness gives an equivalence of presheaves colim_j Map_C_S(c,X_j)≃Map_C_S(c,X_infinity), pointwise on every compact c. Their categories of elements are the compact-source slices. In a filtered diagram, the infinity-colimit of these element categories is classified by the filtered pointwise presheaf colimit: any finite coherent simplex factors at a common stage and two such representatives agree at a later stage; the finite-limit/filtered-colimit interchange supplies compatibility of all boundaries. This is the categorical equality used explicitly in NS I.4.1(iii). The actual filtered-unstraightening comparison is a construction input, using the classified filtered right-fibration comparison. The published HTT Proposition 5.3.5.3 proof realizes this filtered presheaf diagram in the contravariant model category of right fibrations over A_S: first replace J by a cofinal filtered poset (5.3.1.16), rectify its coherent diagram (4.2.4.4), and use that contravariant equivalences are stable under filtered colimits. Thus the ordinary filtered colimit over A_S computes the homotopy colimit. Filtered colimits of the underlying quasi-categories compute their categorical filtered colimit; all horn and finite-boundary data occur at some common stage. This supplies the actual source model behind the filtered category-of-elements comparison, while its implementation and size comparisons remain held.

## Depends on

- [The compact-source overcategory](compact-source-overcategory.md)
- [Kappa-filtered infinity-category](../../../../../../CategoryTheory/accessible-and-presentable-categories/infinity-categories/accessibility-and-ind-categories/kappa-filtered-infinity-category.md)
- [Colimit in an infinity-category](../../../../../../CategoryTheory/higher-categories/infinity-category-theory/limits-and-kan-extensions/infinity-colimit.md)

## Proof depends on

- [The compact-source overcategory is filtered](compact-source-overcategory-is-filtered.md)
- [Right fibrations classify contravariant space-valued diagrams](../../../../../../CategoryTheory/higher-categories/infinity-category-theory/functors-and-equivalences/fibrations-and-straightening/right-fibration-classification.md)
- [Filtered space colimits and small limits](../../../../../../CategoryTheory/higher-categories/hermitian-k-theory/stable-completions/filtered-space-colimits-small-limit-criterion.md)
- [Colimits in functor infinity-categories are pointwise](../../../../../../CategoryTheory/higher-categories/infinity-category-theory/limits-and-kan-extensions/pointwise-functor-colimits.md)

## Expansion

Construct the comparison between the chosen symmetric-spectrum localization and the stable presentable spectrum infinity-category, together with the coherent functor-category and derived Kan-extension models. Construct the filtered colimit of the classified right fibrations and its comparison with the U-small compact-source slice of the colimit, using the full finite-simplex compatibility argument.

## Sources

- Thomas Nikolaus and Peter Scholze, On topological cyclic homology, Acta Mathematica 221 (2018), 203–409 — [checked edition](https://doi.org/10.4310/ACTA.2018.v221.n2.a1), Theorem I.4.1(iii) proof, displayed (Sp^S)^omega_{/X}=colim_i (Sp^S)^omega_{/X_i}, author p28.
- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton University Press (2009), corrected author edition of 2 August 2012 — [checked edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Proposition 5.3.5.3 and its contravariant-model filtered-colimit proof, pp399–400; Proposition 5.3.1.16 and proof, pp382–383; Propositions 4.2.4.4 and 4.2.4.1 used there; Propositions 4.2.3.8 and Corollary 4.2.3.10 cited by NS.
