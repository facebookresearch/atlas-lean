# Creation of a diagram limit

Let K:J → C be a diagram and F:C → D a functor. Creation of the limit of K consists of reflection of limiting cones on K, together with a choice, for every limiting cone c on the composite, of a cone on K and an isomorphism from its image under F to c. Reflection means that a cone is limiting whenever its image is limiting.

## Idea

The forgetful functor from groups to sets creates binary products. On the product set, requiring both projections to be homomorphisms forces multiplication to be coordinatewise.

## Statements

- [Creating a limit](creating-a-limit.md) — `CategoryTheory.CreatesLimit`.

## In Mathlib

- [The universe-lift functor creates limits with small object index](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Preserves/Ulift.lean#L55 "CategoryTheory.Limits.Types.instCreatesLimitsOfSizeUliftFunctor")
