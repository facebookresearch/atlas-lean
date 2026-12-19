# Functor categories

For categories $C$ and $D$, the functors from $C$ to $D$ form a category whose morphisms are natural transformations. Its identity on a functor has identity components, and its composition is vertical composition, computed at each object of $C$.

## Idea

A map between functors must respect every arrow of the source category. Once that holds, composing maps only requires composing matching components.

## Statements

- [Functor categories: definition](statement.md) (`CategoryTheory.Functor.category`)

## In Mathlib

- [Send an object to its constant diagram and a morphism to the same component at every index](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Functor/Const.lean#L36 "CategoryTheory.Functor.const")
