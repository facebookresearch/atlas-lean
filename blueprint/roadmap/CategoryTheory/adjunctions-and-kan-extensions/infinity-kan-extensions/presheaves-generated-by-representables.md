# Representables generate presheaves under small colimits

For a small infinity-category C, the essential image of its Yoneda embedding generates P(C) under small colimits.

## Proof sketch

Let D be the smallest full subcategory containing the representables and closed under small colimits. Free cocompletion supplies a colimit-preserving functor P(C) → D whose restriction is Yoneda. Its composite with D → P(C) agrees with the identity by the same universal property, so D=P(C).

## Depends on

- [Space-valued presheaves on a small infinity-category](../../higher-categories/infinity-category-theory/yoneda-and-presheaves/infinity-presheaf-category.md)
- [The higher Yoneda embedding](../../higher-categories/infinity-category-theory/yoneda-and-presheaves/infinity-yoneda-embedding.md)
- [Colimit in an infinity-category](../../higher-categories/infinity-category-theory/limits-and-kan-extensions/infinity-colimit.md)

## Proof depends on

- [Presheaves are the free small-colimit completion](presheaves-free-cocompletion.md)

## Sources

- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton University Press (2009), corrected author edition of 2 August 2012 — [source edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Corollary 5.1.5.8, complete proof.
