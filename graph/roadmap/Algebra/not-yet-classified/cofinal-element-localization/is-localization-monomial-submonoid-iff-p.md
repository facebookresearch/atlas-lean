# Is Localization monomial Submonoid iff powers

Localizing an additive monoid algebra over a commutative semiring at all monomials is
equivalent to localizing at powers of one cofinal monomial. The case of commutative rings `k`
and `A` is a special case.

## Remarks

For commutative rings there is a general form: if $R$ and $A$ are commutative rings with an $R$-algebra structure on $A$, and $S$ and $T$ are submonoids of $R$ with the same [saturation](../../../RingTheory/ideals-and-constructions/localization-of-rings-and-modules/elements-made-invertible-by-localization/localizing-at-the-saturation.md), then $A$ is a localization of $R$ at $S$ if and only if $A$ is a localization of $R$ at $T$.

## Sources

- Mathlib, [`IsLocalization.isLocalization_iff_of_saturation_eq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Localization/Saturation.lean#L42 "IsLocalization.isLocalization_iff_of_saturation_eq"), for the remark.
