# Closed and proper convex cones

Let $R$ be a partially ordered semiring with order-compatible addition and multiplication, and $E$ a topological space with the structure of an $R$-module. A proper cone in this convention is a closed submodule over the nonnegative scalars of $R$: it contains zero and is closed under addition and nonnegative scalar multiplication.

## Idea

The name does not impose the extra requirement that the cone contain no line. For example, the whole ambient space is a closed cone in this sense.

## Statements

- [Closed cones as nonnegative-scalar submodules](closed-cones-as-nonnegative-scalar-submodules.md) (`ProperCone`)

## In Mathlib

- [`PointedCone.closure`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Convex/Cone/Closure.lean#L62 "PointedCone.closure") — Taking the topological closure of a cone containing zero (`Mathlib/Analysis/Convex/Cone/Closure`).
