# Functor objects into quasi-categories are quasi-categories

For a simplicial set K and a quasi-category C, the simplicial internal hom C^K is a
quasi-category. It is the infinity-category Fun(K,C): its vertices are simplicial maps K
→ C and its edges are natural transformations.

## Proof sketch

The Joyal simplicial-set model is cartesian: taking an internal hom into a fibrant
object preserves fibrancy. Equivalently, the inner-anodyne pushout-product lifting
theorem transfers inner-horn fillers to C^K.

## Depends on

- [Simplicial set](../../../simplicial-set.md)
- [Quasi-categories and inner horn fillers](../../quasi-category.md)
- [Mapping](../../../../../AlgebraicGeometry/not-yet-classified/simplicial-derived-models/mapping.md)

## Proof depends on

- [Bergner and Joyal presentations are Quillen equivalent](../model-structures-and-fibrations/bergner-joyal-quillen-equivalence.md)

## Sources

- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton University Press (2009), corrected author edition of 2 August 2012 — [checked edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Notation 1.2.7.2 and Proposition 1.2.7.3(1); proof deferred there to §2.2.5.
- The mathlib Community, mathlib4 at fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [checked edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicTopology/SimplicialSet/AnodyneExtensions/Inner/PushoutProduct.lean), quasi-category instance for ((ihom A).obj X), lines 145–157.
