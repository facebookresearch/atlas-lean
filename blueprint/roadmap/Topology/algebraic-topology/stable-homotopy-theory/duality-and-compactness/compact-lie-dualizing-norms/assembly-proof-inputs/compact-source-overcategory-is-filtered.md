# The compact-source overcategory is filtered

For every X in C_S, A_S/X is a filtered infinity-category. More precisely every finite simplicial diagram of compact-source arrows into X has a cocone whose source is compact. This remains true for X=0 and for empty S.

## Proof sketch

The compact objects in a stable category are closed under finite colimits: mapping out converts a finite colimit into a finite limit, and filtered space colimits commute with finite limits. Form the finite colimit c of a finite diagram of compact domains and the induced arrow c→X. It gives a coherent cocone in the slice. The zero-source arrow ensures nonemptiness. Thus every finite simplicial diagram admits a cocone, which is the source's definition of filtered. This is also the filtered category-of-elements criterion for an Ind object.

## Depends on

- [The compact-source overcategory](compact-source-overcategory.md)
- [Kappa-filtered infinity-category](../../../../../../CategoryTheory/accessible-and-presentable-categories/infinity-categories/accessibility-and-ind-categories/kappa-filtered-infinity-category.md)

## Proof depends on

- [Small colimits of compact objects](../../../../../../CategoryTheory/accessible-and-presentable-categories/infinity-categories/accessibility-and-ind-categories/compact-objects-small-colimits.md)
- [Filtered colimits and small limits of spaces](../../../../../../CategoryTheory/limits-and-colimits/infinity-categorical-limits/filtered-colimits-small-limits-spaces.md)
- [Colimits in functor infinity-categories are pointwise](../../../../../../CategoryTheory/higher-categories/infinity-category-theory/limits-and-kan-extensions/pointwise-functor-colimits.md)
- [Ind-completion of a small infinity-category](../../../../../../CategoryTheory/accessible-and-presentable-categories/infinity-categories/accessibility-and-ind-categories/ind-completion.md)

## Expansion

1. Show that the finite colimit of the compact domains of a finite
   coherent slice diagram is compact, and that its cocone induces a
   coherent arrow into the fixed target.
2. Check the empty-diagram case using the zero source and identify the
   resulting extension test with filteredness of the classified right fibration.

## Sources

- Thomas Nikolaus and Peter Scholze, On topological cyclic homology, Acta Mathematica 221 (2018), 203–409 — [checked edition](https://doi.org/10.4310/ACTA.2018.v221.n2.a1), Theorem I.4.1(ii)–(iii) proof and its use of (Sp^S)^omega_{/X}, author pp. 28–29.
- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton University Press (2009), corrected author edition of 2 August 2012 — [checked edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Definition 5.3.1.7 and Remark 5.3.1.9; Remark 5.3.5.2 and Corollary 5.3.5.4, pp. 399–400.
