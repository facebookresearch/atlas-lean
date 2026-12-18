# A common accessibility rank for a functor

For an accessible functor $F:C\to D$ between accessible categories, all relative to the same universe, there is a regular cardinal $\kappa$ there such that $C$ and $D$ are $\kappa$-accessible, $F$ preserves small $\kappa$-filtered colimits, and $F$ sends $\kappa$-presentable objects to $\kappa$-presentable objects.

## Idea

A set of fewer than κ generators gives a useful picture. To compare presentations before and after applying the functor, the bounds on both sets of generators and on preservation must all fit the same size test.

## Statements

- [A common accessibility rank for a functor: statement](statement.md) (`CategoryTheory.IsCardinalAccessibleCategory.uniformization`)

## In Mathlib

- [Sharply smaller cardinals and accessibility ranks (`SharplyLT`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Presentable/SharplyLT/Basic.lean#L52 "Cardinal.SharplyLT")
- [Presentable objects and their preservation (`PreservesCardinalPresentable`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Presentable/PreservesCardinalPresentable.lean#L25 "CategoryTheory.Functor.PreservesCardinalPresentable")
- [Accessible functors and the solution set condition (`of_isCardinalAccessible`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Presentable/SolutionSetCondition.lean#L32 "CategoryTheory.SolutionSetCondition.of_isCardinalAccessible")
