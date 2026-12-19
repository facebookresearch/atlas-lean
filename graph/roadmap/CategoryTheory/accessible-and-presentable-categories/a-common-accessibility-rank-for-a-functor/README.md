# A common accessibility rank for a functor

Fix a universe of small diagrams. A functor is accessible if, for some regular cardinal $\lambda$, it preserves colimits indexed by small $\lambda$-filtered categories. A category is $\lambda$-filtered if every small diagram in it with fewer than $\lambda$ arrows admits a cocone. Let $F:C\to D$ be accessible between categories accessible in this universe. There is one regular cardinal $\kappa$ in the universe such that both categories are $\kappa$-accessible, $F$ preserves small $\kappa$-filtered colimits, and $F$ carries $\kappa$-presentable objects to $\kappa$-presentable objects. Here an object is $\kappa$-presentable if mapping out of it preserves those colimits; $\kappa$-accessibility of a category requires those colimits and an essentially small family of such objects generating it by them.

## Idea

A set of fewer than κ generators gives a useful picture. To compare presentations before and after applying the functor, the bounds on both sets of generators and on preservation must all fit the same size test.

## Statements

- [A common accessibility rank for a functor: statement](statement.md) (`CategoryTheory.IsCardinalAccessibleCategory.uniformization`)

## In Mathlib

- [Sharply smaller cardinals and accessibility ranks (`SharplyLT`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Presentable/SharplyLT/Basic.lean#L52 "Cardinal.SharplyLT")
- [Presentable objects and their preservation (`PreservesCardinalPresentable`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Presentable/PreservesCardinalPresentable.lean#L25 "CategoryTheory.Functor.PreservesCardinalPresentable")
- [Accessible functors and the solution set condition (`of_isCardinalAccessible`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Presentable/SolutionSetCondition.lean#L32 "CategoryTheory.SolutionSetCondition.of_isCardinalAccessible")
