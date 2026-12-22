# Binary biproduct data

For objects $P,Q$ in a category with zero morphisms, binary biproduct data consist of an object $B$, inclusions of $P,Q$ into $B$, and projections from $B$ to them. A projection after its matching inclusion is the identity and after the other inclusion is zero. The projections exhibit $B$ as a product and the inclusions exhibit it as a coproduct: in each case the mediating arrow exists uniquely.

## Idea

The product property determines arrows into the common object; the coproduct property determines arrows out. The four composition rules identify the coordinate selected by each projection.

## Statements

- [Binary biproduct data: definition](statement.md) — `CategoryTheory.Limits.BinaryBiproductData`.

## In Mathlib

- [Constructing a binary biproduct of functors object by object (`pointwiseBinaryBiproductData`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/FunctorCategory/BinaryBiproducts.lean#L59 "CategoryTheory.Limits.pointwiseBinaryBiproductData")
