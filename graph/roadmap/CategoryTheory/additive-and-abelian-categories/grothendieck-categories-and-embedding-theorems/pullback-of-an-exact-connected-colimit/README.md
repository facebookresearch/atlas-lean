# Pullback of an exact connected colimit

Let $J$ be a connected category and $C$ a category with pullbacks and all $J$-shaped colimits. Suppose the colimit functor on $J$-diagrams preserves finite limits. Given a functor $F:J\to C$, a colimit cocone with legs $F(j)\to B$ and an arrow $p:X\to B$, the induced cocone $F(j)\times_B X\to X$ admits a colimit structure: every cocone on this pullback diagram factors uniquely through these projections.

## Idea

Pulling back the whole diagram introduces a constant diagram on $X$. Connectedness ensures that its colimit is still $X$, rather than a coproduct with one summand per component.

## Statements

- [Pullback of an exact connected colimit](statement.md) — `CategoryTheory.Limits.IsColimit.pullbackOfHasExactColimitsOfShape`.
