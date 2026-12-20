# Points of a Grothendieck site

A point of (C,J) with values in universe w is a functor Φ:C → Type w whose category of elements is cofiltered and initially w-small (it admits an initial functor from a w-small category). For each covering sieve on X and every x in Φ(X), some arrow f:Y → X of the sieve carries an element of Φ(Y) to x.

## Idea

The fiber functor is covariant: a chosen probe over a smaller object maps to one over a larger object. Coverings have to reach every probe, not just meet the object abstractly.

## Statements

- [Points of a Grothendieck site](statement.md) — `CategoryTheory.GrothendieckTopology.Point`.

## In Mathlib

- [Maps between site points — `CategoryTheory.GrothendieckTopology.Point.Hom`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/Point/Category.lean#L37 "CategoryTheory.GrothendieckTopology.Point.Hom")
- [Pulling a point back along a functor of sites — `CategoryTheory.GrothendieckTopology.Point.comap`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/Point/Comap.lean#L39 "CategoryTheory.GrothendieckTopology.Point.comap")
- [Mapping a site point along a functor — `CategoryTheory.GrothendieckTopology.Point.map`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/Point/Map.lean#L49 "CategoryTheory.GrothendieckTopology.Point.map")
- [Constructing a point from a cofiltered diagram — `CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/Point/OfIsCofiltered.lean#L135 "CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered")
- [Points over an object of the site — `CategoryTheory.GrothendieckTopology.Point.over`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/Point/Over.lean#L43 "CategoryTheory.GrothendieckTopology.Point.over")
- [Evaluation points for the bottom topology — `CategoryTheory.GrothendieckTopology.pointBot`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/Point/Presheaf.lean#L36 "CategoryTheory.GrothendieckTopology.pointBot")
