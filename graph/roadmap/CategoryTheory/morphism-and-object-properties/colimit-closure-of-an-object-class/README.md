# Colimit closure of an object class

Let $P$ be a class of objects in a category $C$, and let $J_i$ be a family of indexing categories. The colimit closure is the least class containing $P$ that contains all isomorphic copies of its members and contains every colimit of a diagram of shape $J_i$ whose values belong to the class, for each $i$.

## Idea

The diagram may use objects already obtained by taking colimits. This differs from taking just one colimit of objects of the original class.

## Statements

- [Generating a class by colimits](definition.md) (`CategoryTheory.ObjectProperty.colimitsClosure`)

## In Mathlib

- [Objects admitting one colimit presentation of a specified shape](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/ObjectProperty/ColimitsOfShape.lean#L131 "CategoryTheory.ObjectProperty.colimitsOfShape")
- [Restricting the sizes of the indexing categories](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/ObjectProperty/ColimitsCardinalClosure.lean#L37 "CategoryTheory.ObjectProperty.colimitsCardinalClosure")
