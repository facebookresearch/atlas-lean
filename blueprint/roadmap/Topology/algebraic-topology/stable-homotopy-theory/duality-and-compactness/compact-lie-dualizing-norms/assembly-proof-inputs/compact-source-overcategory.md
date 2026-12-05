# The compact-source overcategory

For a compactly generated presentable stable infinity-category C_S=Fun(S,Sp_U), choose a U-small skeleton A_S of its full idempotent-complete stable subcategory of compact objects. For X in C_S define A_S/X=A_S times_C_S (C_S)_{/X}. Its objects are compact-source arrows c→X and all morphisms and higher simplices are those of the infinity-categorical slice. It is the right fibration over A_S classified by c↦Map_C_S(c,X), restricted from Yoneda. The expression is independent, up to equivalence, of the compact skeleton. Such a skeleton exists: the compact objects form the finite-colimit and retract closure of the U-small family {Sigma^n s!S | s in S_0, n in Z}. For every X in C_S, A_S/X is essentially U-small.

## Proof sketch

Pull back the source projection of the actual slice infinity-category. Mapping into X is contravariant in the source, so its unstraightening is a right fibration. A change of skeleton is an equivalence over the full compact subcategory and induces an equivalence of these slices. NS writes (Sp^S)^omega_{/X}; the size convention here follows its instruction to resolve set-theoretic issues by a compatible larger universe and compact-object bounds. The U-small family {Sigma^n s!S | s in S_0, n in Z} has an essentially U-small stable finite-colimit and retract closure: C_S is locally U-small, so each finite coherent diagram, idempotent splitting and mapping space is U-small, and iterating the finite-colimit closure and idempotent completion preserves this bound. Compact generation identifies that closure with the full compact subcategory; this is the compact generator/Ind comparison, not a size statement about arbitrary objects of C_S. Choose an actual U-small skeleton A_S of that closure. For any U-small X, the presheaf c↦Map_C_S(c,X) is U-valued on this U-small base; its right fibration/category of elements is essentially U-small, hence A_S/X supplies the U-small comma diagram needed by the actual left-Kan theorem. Sp_U is never assumed to admit arbitrary V-small colimits.

## Depends on

- [Spectra parametrized by a space](../../../spectral-structures-and-cohomology/stable-duality-and-transfer/parametrized-spectra.md)
- [Kappa-compact object in an infinity-category](../../../../../../CategoryTheory/accessible-and-presentable-categories/infinity-categories/accessibility-and-ind-categories/kappa-compact-object.md)
- [Right fibrations classify contravariant space-valued diagrams](../../../../../../CategoryTheory/higher-categories/infinity-category-theory/functors-and-equivalences/fibrations-and-straightening/right-fibration-classification.md)
- [Space-valued presheaves on a small infinity-category](../../../../../../CategoryTheory/higher-categories/infinity-category-theory/yoneda-and-presheaves/infinity-presheaf-category.md)

## Proof depends on

- [Unstraightening commutes with base change](../../../../../../CategoryTheory/higher-categories/infinity-category-theory/functors-and-equivalences/fibrations-and-straightening/unstraightening-base-change.md)
- [Point-induced spheres detect and generate local systems](point-induced-spheres-detect-and-generate.md)

## Expansion

Construct the comparison between the chosen symmetric-spectrum localization and the stable presentable spectrum infinity-category, together with the coherent functor-category and derived Kan-extension models. Construct the U-small finite-colimit/retract closure of the shifted point-induced sphere family, its equivalence with the compact subcategory, and the U-small right-fibration model of every compact-source slice.

## Sources

- Thomas Nikolaus and Peter Scholze, On topological cyclic homology, Acta Mathematica 221 (2018), 203–409 — [checked edition](https://doi.org/10.4310/ACTA.2018.v221.n2.a1), Theorem I.4.1 proof, compact-source indexing category, author pp28–29; size paragraph immediately before proof, p28.
- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton University Press (2009), corrected author edition of 2 August 2012 — [checked edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Definition 5.3.5.1 and Remark 5.3.5.2, pp399–400; space-valued right-fibration classification, Theorem 2.2.1.2 and §3.3.2; Lemma 5.4.2.4 and proof, pp420–421; Proposition 5.4.2.17, pp423–424; Proposition 5.5.7.8, pp499–500, compact-object/Ind correspondence; Proposition 5.3.4.17, pp398–399, finite-colimit and retract compactness proof.
