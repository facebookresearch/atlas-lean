# Grothendieck abelian categories

Fix a universe $w$. An abelian category is Grothendieck relative to $w$ when its hom types are $w$-small up to bijection, it has colimits of $w$-small filtered diagrams, for each such indexing category $J$ the colimit functor from $J$-diagrams to the category preserves finite limits, and it has a separator (an object whose maps into the source distinguish parallel arrows by precomposition).

## Idea

The four requirements do different jobs. A separator lets one test equality of individual maps, while exactness controls passage from a filtered diagram to its colimit.

## Statements

- [Grothendieck abelian categories: definition](statement.md) — `CategoryTheory.IsGrothendieckAbelian`.

## In Mathlib

- [Existence of a coseparator in a Grothendieck abelian category](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Abelian/GrothendieckCategory/Coseparator.lean#L23 "CategoryTheory.IsGrothendieckAbelian.instHasCoseparator")
