# Exact compact restriction determines colimit-preserving functors

For C_S=Fun(S,Sp_U) and its compact subcategory A_S, restriction gives an equivalence of full infinity-categories Fun^L(C_S,Sp_U)≃Fun^Ex(A_S,Sp_U). The inverse sends F to the filtered Kan extension X↦colim_(c→X in A_S/X) F(c), using the U-small compact skeleton and its essentially U-small slice. The equivalence includes spaces of coherent natural transformations. Fun^L means all U-small colimits, not only filtered colimits.

## Proof sketch

Use C_S≃Ind(A_S). The existing filtered Ind universal property gives the full equivalence between filtered-colimit-preserving extensions and arbitrary functors on A_S. Since A_S is stable with finite colimits, its exact functors preserve finite colimits. HTT 5.5.1.9 then upgrades their filtered extensions to all-small-colimit-preserving functors, and conversely restriction of a colimit-preserving functor is exact. The full faithfulness comes from HTT 5.3.5.10, not from 5.5.1.9 alone, which is a colimit-preservation criterion. Pointwise Kan extension gives the displayed formula. The small compact skeleton and essentially U-small commas are supplied by the compact-source overcategory theorem, so the reused U-small-domain Kan adjunction applies without assuming V-colimits in Sp_U.

## Depends on

- [Compact Ind reconstruction for spectral local systems](spectral-local-system-compact-ind-reconstruction.md)
- [Exact functors between stable ∞-categories](../../../../../../CategoryTheory/higher-categories/stable-infinity-categories/exact-functor-characterization.md)
- [Pointwise left Kan extension](../../../../../../CategoryTheory/adjunctions-and-kan-extensions/infinity-kan-extensions/pointwise-left-kan-extension.md)

## Proof depends on

- [The filtered Ind universal property](../../../../../../CategoryTheory/accessible-and-presentable-categories/infinity-categories/accessibility-and-ind-categories/presheaves-and-ind-completions/ind-filtered-colimit-universal-property.md)
- [Ind from compact generators](../../../../../../CategoryTheory/accessible-and-presentable-categories/infinity-categories/accessibility-and-ind-categories/presheaves-and-ind-completions/ind-compact-generation-equivalence.md)
- [The compact-source overcategory is filtered](compact-source-overcategory-is-filtered.md)

## Expansion

Construct the comparison between the chosen symmetric-spectrum localization and the stable presentable spectrum infinity-category, together with the coherent functor-category and derived Kan-extension models. Construct the full infinity-categorical Kan adjunction and its restriction to exact functors, with the U-small comma bounds.

## Sources

- Thomas Nikolaus and Peter Scholze, On topological cyclic homology, Acta Mathematica 221 (2018), 203–409 — [checked edition](https://doi.org/10.4310/ACTA.2018.v221.n2.a1), Theorem I.4.1(iii) and (v) proof, compact-restriction argument, author p29.
- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton University Press (2009), corrected author edition of 2 August 2012 — [checked edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Proposition 5.3.5.10, pp401–402; Proposition 5.5.1.9 and full proof, pp457–458.
