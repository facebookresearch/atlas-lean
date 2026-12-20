# Light condensed sets associated to spaces

For a space $X$ in universe $u$, its associated light condensed set has as sections on each second-countable profinite test space $S$ (a light profinite space) in that universe the continuous maps $S\to X$. A map of test spaces acts by precomposition.

## Idea

A two-point discrete test space detects pairs of points of X. An infinite light profinite test space also asks whether a whole family of points varies continuously.

## Statements

- [Light condensed sets associated to spaces: definition](statement.md) (`TopCat.toLightCondSet`)

## In Mathlib

- [From a light profinite space to its light condensed set (`lightProfiniteToLightCondSet`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Condensed/Light/Functors.lean#L32 "lightProfiniteToLightCondSet")
- [The adjunction between spaces and light condensed sets (`topCatAdjunction`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Condensed/Light/TopCatAdjunction.lean#L126 "LightCondSet.topCatAdjunction")
