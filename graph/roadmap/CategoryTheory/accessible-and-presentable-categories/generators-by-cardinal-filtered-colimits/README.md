# Generators by cardinal-filtered colimits

In a category $C$, for a regular cardinal $\kappa$, an object property $P$ generates by $\kappa$-filtered colimits if mapping out of any member preserves small $\kappa$-filtered colimits (the member is $\kappa$-presentable) and every object admits a colimit presentation by members of $P$ indexed by a small $\kappa$-filtered category.

## Idea

A set is the directed union of its finite subsets. Taking finite sets as building blocks exhibits generation at the first infinite regular cardinal without choosing one presentation that works for every set.

## Statements

- [Generators by cardinal-filtered colimits: definition](statement.md) (`CategoryTheory.ObjectProperty.IsCardinalFilteredGenerator`)

## In Mathlib

- [All κ-presentable objects generate a κ-accessible category by κ-filtered colimits](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Presentable/Dense.lean#L32 "CategoryTheory.isCardinalFilteredGenerator_isCardinalPresentable")
