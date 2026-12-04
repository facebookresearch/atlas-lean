# Left-adjoint existence for presentable infinity-categories

A functor F:C → D between presentable infinity-categories has a left adjoint if and only if F is accessible and preserves all small limits.

## Proof sketch

Necessity follows because right adjoints preserve limits and adjoints between accessible infinity-categories are accessible. Conversely, for each d in D the covariant functor c ↦ Map_D(d,Fc) is accessible and preserves small limits. Corepresentability supplies its representing object in C, and the dual adjoint-assembly criterion gives a left adjoint to F.

## Depends on

- [Presentable infinity-category](../accessibility-and-ind-categories/presentable-infinity-category.md)
- [Accessible functor of infinity-categories](../accessibility-and-ind-categories/accessible-infinity-functor.md)
- [Limit in an infinity-category](../../../higher-categories/infinity-category-theory/limits-and-kan-extensions/infinity-limit.md)
- [Adjunction of infinity-categories](../../../higher-categories/infinity-category-theory/functors-and-equivalences/functors-and-adjunctions/infinity-adjunction.md)

## Proof depends on

- [Corepresentability in a presentable infinity-category](../accessibility-and-ind-categories/presheaves-and-ind-completions/accessible-category-constructions/presentable-covariant-corepresentability.md)
- [Adjoints between accessible infinity-categories are accessible](adjoints-between-accessible-categories-are-accessible.md)
- [Representability criterion for higher adjoints](../../../higher-categories/infinity-category-theory/yoneda-and-presheaves/representability-criterion-for-adjoints.md)
- [Right adjoints of infinity-categories preserve limits](../../../higher-categories/infinity-category-theory/limits-and-kan-extensions/infinity-right-adjoints-preserve-limits.md)

## Sources

- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton University Press (2009), corrected author edition of 2 August 2012 — [source edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Corollary 5.5.2.9(2), complete proof.
