# Preservation of a diagram limit

For a diagram K:J → C, a functor F:C → D preserves the limit of K if sending every leg and the vertex of any limiting cone on K through F produces a limiting cone on the composite diagram.

## Idea

The empty diagram is a useful test: its limit is a terminal object. A functor may pass this test without preserving the limit of a pair of objects, which asks it to preserve a binary product.

## Statements

- [Preserving a limit](preserving-a-limit.md) — `CategoryTheory.Limits.PreservesLimit`.

## In Mathlib

- [Comparison with the chosen limit — `CategoryTheory.preservesLimitIso`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Preserves/Limits.lean#L53 "CategoryTheory.preservesLimitIso")
- [Preservation as a property of objects in a functor category — `CategoryTheory.ObjectProperty.preservesLimit`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/ObjectProperty/FunctorCategory/PreservesLimits.lean#L34 "CategoryTheory.ObjectProperty.preservesLimit")
- [Turning colimit preservation into limit preservation by taking opposites — `CategoryTheory.Limits.preservesLimit_op`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Preserves/Opposites.lean#L32 "CategoryTheory.Limits.preservesLimit_op")
- [Joint detection of limiting cones — `CategoryTheory.JointlyReflectIsomorphisms.jointlyReflectsLimit`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Functor/ReflectsIso/Limits.lean#L34 "CategoryTheory.JointlyReflectIsomorphisms.jointlyReflectsLimit")
