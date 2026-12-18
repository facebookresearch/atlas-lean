# Existence of a limiting cone

A diagram has a limit if there exists a cone on it such that every other cone admits a unique morphism to that cone.

## Idea

For a discrete pair of objects, a cone is a pair of maps out of one object. The limiting cone is a product: prescribing the two coordinates specifies the map to the product without any further choices.

## Statements

- [Existence of a limit](existence-of-a-limit.md) — `CategoryTheory.Limits.HasLimit`.
- [A cone over a diagram](a-cone-over-a-diagram.md) — `CategoryTheory.Limits.Cone`. This supplies the cone data to which the main statement adds the universal factorisation property.

## In Mathlib

- [A limiting cone is terminal among cones — `CategoryTheory.Limits.Cone.isLimitEquivIsTerminal`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/ConeCategory.lean#L158 "CategoryTheory.Limits.Cone.isLimitEquivIsTerminal")
