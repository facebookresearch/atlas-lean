# Creating limits of group objects

Let $C$ be a cartesian monoidal category with limits of shape $J$. The forgetful functor from group objects in $C$ to monoid objects in $C$ creates limits of shape $J$: a limiting cone on the underlying diagram of monoids lifts to a limiting cone of group objects.

## Idea

Every generalized element of the limiting monoid projects to a compatible family of group elements. Inverting each component gives another compatible family, so inversion lifts to the limit.

## Statements

- [Creation of limits by the functor forgetting inverses](statement.md) ([Mathlib instance](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/Cartesian/GrpLimits.lean#L50 "CategoryTheory.instCreatesLimitsOfShapeGrpMonForget₂Mon")).
