# Existence of a limiting cone

Let $F:J\to C$ be a diagram. A cone on $F$ consists of an object $L$ and compatible arrows $L\to F(j)$. The diagram has a limit if there exists such a cone for which every other cone admits a unique arrow from its vertex to $L$ commuting with all the cone legs. This is an existence condition, not a choice of limit.

## Idea

For a discrete pair of objects, a cone is a pair of maps out of one object. The limiting cone is a product: prescribing the two coordinates specifies the map to the product without any further choices.

## Statements

- [Existence of a limit](existence-of-a-limit.md) — `CategoryTheory.Limits.HasLimit`.
- [A cone over a diagram](a-cone-over-a-diagram.md) — `CategoryTheory.Limits.Cone`. This supplies the cone data to which the main statement adds the universal factorisation property.

## In Mathlib

- [A limiting cone is terminal among cones — `CategoryTheory.Limits.Cone.isLimitEquivIsTerminal`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/ConeCategory.lean#L158 "CategoryTheory.Limits.Cone.isLimitEquivIsTerminal")
