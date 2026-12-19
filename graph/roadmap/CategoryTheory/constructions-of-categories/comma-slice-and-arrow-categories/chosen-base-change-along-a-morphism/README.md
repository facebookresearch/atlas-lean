# Chosen base change along a morphism

For an arrow $f:Y\to X$ in a category, chosen pullback data along $f$ consist of a functor from the slice over $X$ to the slice over $Y$, together with an adjunction exhibiting this functor as right adjoint to postcomposition by $f$.

## Idea

A choice on individual objects is not the whole package: it must be functorial, and the adjunction relates maps before and after changing base.

## Statements

- [Chosen base change along a morphism: definition](statement.md) (`CategoryTheory.ChosenPullbacksAlong`)

## In Mathlib

- [Base change in slice categories (`pullback`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Comma/Over/Pullback.lean#L59 "CategoryTheory.Over.pullback")
