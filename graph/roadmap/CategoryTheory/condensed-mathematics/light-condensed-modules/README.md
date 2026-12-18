# Light condensed modules

For a ring $R$ in universe $u$, the category of light condensed $R$-modules consists of sheaves of $R$-modules in that universe on the coherent site of light profinite spaces. Its morphisms are natural transformations with linear components, and they compose pointwise.

## Idea

For a finite discrete test space with two points, its cover by the two singletons identifies sections with pairs. Addition and scalar multiplication on those sections can therefore be read coordinate by coordinate.

## Statements

- [Light condensed modules: definition](statement.md) (`LightCondMod`)

## In Mathlib

- [Countable products of light condensed modules are exact](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Condensed/Light/AB.lean#L32 "LightCondensed.instCountableAB4StarLightCondMod")
- [Light condensed modules admit countable limits](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Condensed/Light/Limits.lean#L24 "instHasCountableLimitsLightCondMod")
