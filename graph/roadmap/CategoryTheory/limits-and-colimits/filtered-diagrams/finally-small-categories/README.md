# Finally small categories

Fix a universe $w$. A category $J$ is finally small in $w$ if there is a category $S$ whose objects and morphisms lie in $w$, and a final functor $F:S\to J$. Here final means that for each $j$ of $J$, the category of arrows $j\to F(s)$ is nonempty and any two of its objects are joined by a zigzag.

## Idea

A category with a terminal object has a final functor from the one-object, one-arrow category. This small index can compute colimits even if the original category has a proper class of objects.

## Statements

- [A small final indexing category](a-small-final-indexing-category.md) — `CategoryTheory.FinallySmall`.

## In Mathlib

- [A small filtered final model — `CategoryTheory.FinallySmall.FilteredFinalModel`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Filtered/FinallySmall.lean#L88 "CategoryTheory.FinallySmall.FilteredFinalModel")
