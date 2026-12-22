# Right orthogonal of an object class

Let $P$ be a class of objects of a category with zero morphisms. Its right orthogonal consists of the objects $Y$ for which every arrow from any member of $P$ to $Y$ equals the zero arrow.

## Idea

The direction matters: vanishing of maps into the test objects instead defines the left orthogonal.

## Statements

- [Right orthogonal of an object class: definition](statement.md) (`CategoryTheory.ObjectProperty.rightOrthogonal`)

## In Mathlib

- [The right orthogonal remains closed under limits of every shape](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/ObjectProperty/OrthogonalLimits.lean#L69 "CategoryTheory.ObjectProperty.instIsClosedUnderLimitsOfShapeRightOrthogonal")
