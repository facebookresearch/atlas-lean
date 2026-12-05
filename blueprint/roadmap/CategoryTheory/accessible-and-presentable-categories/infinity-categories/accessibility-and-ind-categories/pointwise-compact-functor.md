# A pointwise compact diagram

If K is κ-small, C admits κ-filtered colimits, and F:K→C has κ-compact values, then F is
κ-compact as an object of Fun(K,C).

## Proof sketch

Induct on the simplicial cells of K. Restriction turns cell-attachment pushouts into
homotopy pullbacks of functor categories, with pointwise κ-filtered colimits; use the
compact pullback criterion. A simplex reduces to its spine and the arrow case, whose
mapping-space pullback has compact endpoints. κ-small coproducts and, when needed, the
κ-small skeletal tower use the filtered-space small-limit comparison. Thus every κ-small
K has the compactness property.

## Depends on

- [Kappa-compact object in an infinity-category](kappa-compact-object.md)

## Proof depends on

- [Compact objects in a category pullback](compact-objects-in-category-pullbacks.md)
- [Filtered colimits and small limits of spaces](../../../limits-and-colimits/infinity-categorical-limits/filtered-colimits-small-limits-spaces.md)
- [Colimits in functor infinity-categories are pointwise](../../../higher-categories/infinity-category-theory/limits-and-kan-extensions/pointwise-functor-colimits.md)

## Sources

- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton, 2009 — [checked edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Proposition 5.3.4.13 and complete cell/spine/product proof, pp395–397.
