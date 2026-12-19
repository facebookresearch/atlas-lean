# Braiding a monoidal category

A braiding consists of isomorphisms $\beta_{X,Y}:X\otimes Y\cong Y\otimes X$ natural in both variables. Two hexagon laws say that moving either object past a tensor product agrees, after associating the factors, with moving it past the two factors successively.

## Idea

A crossing can be undone using its inverse. Nothing in these laws requires crossing back in the same direction to undo the first crossing; that is the additional symmetry condition.

## Statements

- [Braiding a monoidal category](statement.md) (`CategoryTheory.BraidedCategory`)

## In Mathlib

- Constructing a braiding from a natural isomorphism of bifunctors and its hexagons: [`CategoryTheory.BraidedCategory.ofBifunctor`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/Braided/Multifunctor.lean#L239 "CategoryTheory.BraidedCategory.ofBifunctor").
- [The induced braiding on the opposite category reverses the inputs to the original crossing](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/Braided/Opposite.lean#L25 "instBraidedCategoryOpposite").
- [Transporting the braiding along a category equivalence](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/Braided/Transport.lean#L29 "CategoryTheory.Monoidal.Transported.instBraidedCategory").
