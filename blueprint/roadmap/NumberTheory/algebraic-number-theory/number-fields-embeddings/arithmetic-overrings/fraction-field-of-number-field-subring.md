# The actual fraction field of a number-field subring is a number field

Let $F$ be a number field and $R\subseteq F$ a unital subring. The canonical embedding $\operatorname{Frac}(R)\to F$ makes $\operatorname{Frac}(R)$ a number field.

## Proof sketch

The subring $R$ is a domain, so its fraction ring is a field. Lift the inclusion $R\to F$ and use the extension equation to identify its restriction to $R$. Any field homomorphism into $F$ is injective: a nonzero element in its kernel would have an inverse and force $1=0$ in $F$. A unital field homomorphism between characteristic-zero fields fixes $\mathbb Q$. Thus the lift is an injective $\mathbb Q$-linear map into the finite-dimensional space $F$, and its domain is finite dimensional. The actual fraction field is a number field and need not equal $F$.

## Depends on

- [Integral closure of ℤ in a field and the ring of integers of a number field](../ring-of-integers.md)

## Proof depends on

- [The fraction ring of a domain is a field](../../../../RingTheory/integral-extensions/integral-closure-and-integrally-closed-rings/fraction-fields-and-integral-elements/fraction-ring-field-structure.md)
- [Lifting an embedding to a fraction field](../../../../RingTheory/integral-extensions/integral-closure-and-integrally-closed-rings/fraction-fields-and-integral-elements/fraction-field-embedding-lift.md)
- [The fraction-field lift extends the base homomorphism](../../../../RingTheory/integral-extensions/integral-closure-and-integrally-closed-rings/fraction-fields-and-integral-elements/fraction-field-lift-extends-base-homomorphism.md)
- [An injective linear preimage is finite dimensional](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional-injective-preimage.md)

## Sources

- Mathlib 4 at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [checked source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Localization/FractionRing.lean#L363), IsFractionRing.lift and FractionRing.field, with FiniteDimensional.of_injective at FiniteDimensional.Defs84.
