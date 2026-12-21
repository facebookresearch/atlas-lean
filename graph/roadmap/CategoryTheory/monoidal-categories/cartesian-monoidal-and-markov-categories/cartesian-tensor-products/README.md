# Cartesian tensor products

In a cartesian monoidal category the tensor unit $I$ is terminal. Write $!_Z:Z\to I$ for the unique arrow. For each $X,Y$, the tensor $X\otimes Y$ is a binary product with projections $\rho_X\circ(1_X\otimes !_Y)$ and $\lambda_Y\circ(!_X\otimes 1_Y)$, where $\rho$ and $\lambda$ are the right and left unitors. Thus each projection discards the other factor before removing the unit.

## Idea

Tensoring often combines two inputs irreversibly. A cartesian tensor is special because its two projections recover the inputs to any pairing map.

## Statements

- [Cartesian tensor products](statement.md) (`CategoryTheory.CartesianMonoidalCategory`)

## In Mathlib

- [In the category of categories the tensor is the product category and the unit is terminal](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/Cartesian/Cat.lean#L60 "CategoryTheory.Cat.instCartesianMonoidalCategory").
- If $C$ is cartesian monoidal, the functor category $[J,C]$ has the pointwise cartesian tensor and product projections: [`CategoryTheory.Functor.cartesianMonoidalCategory`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/Cartesian/FunctorCategory.lean#L30 "CategoryTheory.Functor.cartesianMonoidalCategory").
- Meets and the top element give the cartesian tensor on a meet semilattice: [`CategoryTheory.SemilatticeInf.cartesianMonoidalCategory`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/Cartesian/InfSemilattice.lean#L37 "CategoryTheory.SemilatticeInf.cartesianMonoidalCategory").
- Pairs and the singleton type supply the cartesian tensor and unit for types: [`CategoryTheory.typesCartesianMonoidalCategory`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/Types/Basic.lean#L23 "CategoryTheory.typesCartesianMonoidalCategory").
