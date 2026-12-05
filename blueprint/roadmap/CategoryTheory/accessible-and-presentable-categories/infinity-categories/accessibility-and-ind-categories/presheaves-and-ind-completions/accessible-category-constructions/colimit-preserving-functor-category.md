# Presentability of colimit-preserving functors

For U-presentable C and D, Fun^L_U(C,D) is U-presentable and has U-small colimits computed pointwise. C may be U-large; the required colimits and presentability remain relative to U.

## Proof sketch

Choose κ with C κ-accessible; C^κ is essentially U-small and κ-cocomplete. The Ind universal property and compact-restriction colimit criterion identify FunL(C,D) with the full subcategory of Fun(C^κ,D) preserving κ-small colimits. The ambient functor category is accessible. Each test-colimit condition is a pullback of the accessible colimit-cone subcategory, and the U-small intersection of all test conditions is accessible. U-small colimits of colimit-preserving functors are pointwise and remain colimit-preserving. Hence the full category is U-presentable. No fixed-rank Ind/diagram commutation is assumed.

## Depends on

- [Presentable infinity-category](../../presentable-infinity-category.md)
- [Ind-completion of a small infinity-category](../../ind-completion.md)

## Proof depends on

- [Colimits detected on compact restrictions](compact-restriction-colimit-criterion.md)
- [The filtered Ind universal property](../ind-filtered-colimit-universal-property.md)
- [Accessibility of a small-domain functor category](accessible-functor-category.md)
- [Accessibility of colimit cones](accessible-colimit-cone-subcategory.md)
- [Pullbacks of accessible categories](../../accessible-category-pullbacks.md)
- [Intersections of accessible full subcategories](accessible-intersections.md)
- [Colimits in functor infinity-categories are pointwise](../../../../../higher-categories/infinity-category-theory/limits-and-kan-extensions/pointwise-functor-colimits.md)

## Sources

- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton, 2009 — [source edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Proposition 5.5.3.8 and complete proof, using Propositions 5.3.5.10, 5.5.1.9, 5.4.4.3, 5.4.7.10 and Example 5.4.7.9.
