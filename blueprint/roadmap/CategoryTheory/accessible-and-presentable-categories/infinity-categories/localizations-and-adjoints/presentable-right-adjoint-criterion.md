# Right-adjoint existence for presentable infinity-categories

A functor F:C → D between presentable infinity-categories has a right adjoint if and only if it preserves all small colimits.

## Proof sketch

If F preserves small colimits, then for every d in D the contravariant functor c ↦ Map_D(Fc,d) sends small colimits in C to limits of spaces. The presentable representability theorem gives a representing object of C. The representability criterion for adjoints assembles these objects into the right adjoint; necessity is preservation of colimits by left adjoints.

## Depends on

- [Presentable infinity-category](../accessibility-and-ind-categories/presentable-infinity-category.md)
- [Adjunction of infinity-categories](../../../higher-categories/infinity-category-theory/functors-and-equivalences/functors-and-adjunctions/infinity-adjunction.md)
- [Colimit in an infinity-category](../../../higher-categories/infinity-category-theory/limits-and-kan-extensions/infinity-colimit.md)

## Proof depends on

- [Contravariant representability in a presentable infinity-category](../accessibility-and-ind-categories/presheaves-and-ind-completions/accessible-category-constructions/presentable-contravariant-representability.md)
- [Representability criterion for higher adjoints](../../../higher-categories/infinity-category-theory/yoneda-and-presheaves/representability-criterion-for-adjoints.md)
- [Left adjoints of infinity-categories preserve colimits](../../../higher-categories/infinity-category-theory/limits-and-kan-extensions/infinity-left-adjoints-preserve-colimits.md)

## Sources

- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton University Press (2009), corrected author edition of 2 August 2012 — [source edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Corollary 5.5.2.9(1), proof and Remark 5.5.2.10.
