# Pullback of an exact connected colimit

Let $J$ be a connected category and $C$ a category with pullbacks and all $J$-shaped colimits. Suppose the colimit functor on $J$-diagrams preserves finite limits. Given a functor $F:J\to C$, a colimit cocone with legs $F(j)\to B$ and an arrow $p:X\to B$, the induced cocone $F(j)\times_B X\to X$ admits a colimit structure: every cocone on this pullback diagram factors uniquely through these projections.

Source: Mathlib, [`CategoryTheory.Limits.IsColimit.pullbackOfHasExactColimitsOfShape`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Abelian/GrothendieckAxioms/Connected.lean#L43 "CategoryTheory.Limits.IsColimit.pullbackOfHasExactColimitsOfShape").
