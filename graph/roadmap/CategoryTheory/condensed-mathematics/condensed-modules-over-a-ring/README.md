# Condensed modules over a ring

For a ring $R$, the category of condensed $R$-modules is the category of sheaves of $R$-modules on compact Hausdorff test spaces with the coherent topology. Maps are natural transformations with $R$-linear components, and identities and composition are pointwise. For test spaces in universe $u$, both the carrier of $R$ and the underlying types of its modules are taken in universe $u+1$.

## Idea

For two sections of a condensed module, restricting their sum to a smaller test space gives the sum of their restrictions. This is why addition can be performed locally before gluing.

## Statements

- [Condensed modules over a ring: definition](statement.md) (`CondensedMod`)

## In Mathlib

- [Exact colimits of a given shape pass to condensed objects under the stated sheafification and limit hypotheses](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Condensed/AB.lean#L38 "Condensed.hasExactColimitsOfShape")
- [Condensed modules admit small limits](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Condensed/Limits.lean#L31 "instHasLimitsCondensedMod")
