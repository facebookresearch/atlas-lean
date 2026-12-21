# Concrete category structures

A concrete structure on a category assigns a carrier set to each object and identifies each hom-set bijectively with a specified type of bundled functions between the carriers. These functions are determined by their values. The functions for identities act as identities, and the function for a composite applies the two functions in order.

## Idea

Not every function between the carriers has to be an arrow. It is the specified bundled functions that correspond to arrows.

## Statements

- [Concrete category structures: definition](statement.md) (`CategoryTheory.ConcreteCategory`)

## In Mathlib

- [Concrete categories and forgetful functors (`forget`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/ConcreteCategory/Forget.lean#L49 "CategoryTheory.forget")
