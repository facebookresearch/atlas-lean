# Representable monoid-valued presheaves

In a cartesian monoidal category, let a monoid-valued presheaf have underlying set-valued presheaf represented by $X$. The representing bijections give $X$ a monoid structure: its unit represents the identity element over the terminal object, and its multiplication represents the product of the two projections over $X\times X$.

## Idea

The projections are the universal pair of generalized elements. Multiplying this single pair determines multiplication on every test object by naturality.

## Statements

- [Representable monoid-valued presheaves](statement.md) (`CategoryTheory.MonObj.ofRepresentableBy`)

## In Mathlib

- Commutativity of the represented monoid for a commutative-monoid-valued presheaf: [`CategoryTheory.IsCommMonObj.ofRepresentableBy`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/Cartesian/CommMon_.lean#L29 "CategoryTheory.IsCommMonObj.ofRepresentableBy").
- Recovering inversion when the represented presheaf takes values in groups: [`CategoryTheory.GrpObj.ofRepresentableBy`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/Cartesian/Grp.lean#L34 "CategoryTheory.GrpObj.ofRepresentableBy").
- Recovering the commutative group structure for abelian-group-valued presheaves: [`CategoryTheory.CommGrpObj.ofRepresentableBy`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/Cartesian/CommGrp_.lean#L37 "CategoryTheory.CommGrpObj.ofRepresentableBy").
- Shrinking the monoid-valued Yoneda functor to the universe of local smallness: [`CategoryTheory.shrinkYonedaMon`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/Cartesian/ShrinkYoneda.lean#L43 "CategoryTheory.shrinkYonedaMon").
