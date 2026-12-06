# Left Kan extension along Yoneda uses small diagram categories

Let C be a U-small infinity-category and let E admit U-small colimits. Every functor F:C
→ E extends along Yoneda to a left Kan extension P_U(C) → E. Its pointwise indexing
category consists of representables over a presheaf and is U-small. A functor P_U(C) → E
is such a left Kan extension if and only if it preserves U-small colimits.

## Proof sketch

A presheaf takes U-small values on a U-small category, so the category of representables
mapping into it is U-small. The source applies the pointwise Kan-extension existence
lemma to those categories and proves preservation of small colimits from the
representable resolution of every presheaf.

## Depends on

- [Space-valued presheaves on a small infinity-category](../../higher-categories/infinity-category-theory/yoneda-and-presheaves/infinity-presheaf-category.md)
- [The higher Yoneda embedding](../../higher-categories/infinity-category-theory/yoneda-and-presheaves/infinity-yoneda-embedding.md)
- [Colimit in an infinity-category](../../higher-categories/infinity-category-theory/limits-and-kan-extensions/infinity-colimit.md)

## Sources

- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton University Press (2009), corrected author edition of 2 August 2012 — [checked edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Lemma 5.1.5.5(1), (2), complete proof; Lemmas 5.1.5.2–5.1.5.3.
