# Limit closure of an object class

Let $P$ be a class of objects in a category $C$, and let $J_i$ be a family of indexing categories. The limit closure is the least class containing $P$ that contains all isomorphic copies of its members and contains every limit of a diagram of shape $J_i$ whose values belong to the class, for each $i$.

## Idea

The diagram may use objects already obtained by taking limits. This differs from taking just one limit of objects of the original class.

## Statements

- [Generating a class by limits](definition.md) (`CategoryTheory.ObjectProperty.limitsClosure`)

## In Mathlib

- [Objects admitting one limit presentation of a specified shape](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/ObjectProperty/LimitsOfShape.lean#L117 "CategoryTheory.ObjectProperty.limitsOfShape")
- [Closure for finite indexing categories](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/ObjectProperty/FiniteLimits.lean#L31 "CategoryTheory.ObjectProperty.IsClosedUnderFiniteLimits")
- [Closure for the discrete two-object shape](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/ObjectProperty/FiniteProducts.lean#L37 "CategoryTheory.ObjectProperty.IsClosedUnderBinaryProducts")
