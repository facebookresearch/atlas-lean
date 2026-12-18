# Local presentability at a regular cardinal

Relative to a size universe, a category is locally $\kappa$-presentable, for regular $\kappa$, if it is locally small, has all small colimits, and has an essentially small class of $\kappa$-presentable objects from which every object is a small $\kappa$-filtered colimit.

## Idea

In sets, finite subsets supply filtered presentations, whereas a coequalizer imposes identifications. The latter is a colimit the category must also admit; it is not simply another step in growing a set by inclusions.

## Statements

- [Local presentability at a regular cardinal: definition](statement.md) (`CategoryTheory.IsCardinalLocallyPresentable`)

## In Mathlib

- [Accessibility of a comma category (`isCardinalAccessibleCategory`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Presentable/Comma.lean#L434 "CategoryTheory.Comma.isCardinalAccessibleCategory")
- [Changing universes by equivalence (`exists_equivalence`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Presentable/EssentiallyLarge.lean#L59 "CategoryTheory.HasCardinalFilteredGenerator.exists_equivalence")
- [Presheaves on a small category with values in a locally κ-presentable category with pullbacks are locally κ-presentable](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Presentable/Presheaf.lean#L77 "CategoryTheory.Presheaf.instIsCardinalLocallyPresentableFunctorOppositeOfHasPullbacks")
