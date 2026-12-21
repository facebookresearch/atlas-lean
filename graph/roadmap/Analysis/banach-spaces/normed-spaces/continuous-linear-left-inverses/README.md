# Continuous linear left inverses

Let $R$ be a semiring and let $E,F$ be additive commutative monoids with $R$-module structures and topologies. A continuous $R$-linear map $f:E\to F$ admits a continuous linear left inverse when some continuous $R$-linear $g:F\to E$ satisfies $g(f(x))=x$ for every $x\in E$. No continuity of addition or scalar multiplication is an extra hypothesis.

## Idea

The identity is required on the domain of $f$, not throughout the target. This is the distinction between recovering inputs and having a two-sided inverse.

## Statements

- [Undoing a continuous linear map on its domain](undoing-a-continuous-linear-map-on-its-domain.md) (`ContinuousLinearMap.HasLeftInverse`)

## In Mathlib

- [Product coordinates from surjective maps with complementary kernels](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Module/Complemented.lean#L66 "ContinuousLinearMap.coe_equivProdOfSurjectiveOfIsCompl") (`Analysis/Normed/Module/Complemented`)
