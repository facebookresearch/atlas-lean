# A normal fraction-field subring contains its ring of integers

Let $E$ be a number field and $R\subseteq E$ a unital subring with $E=\operatorname{Frac}(R)$. If $R$ is integrally closed, then $\mathcal O_E\subseteq R$.

## Proof sketch

An element of $\mathcal O_E$ is integral over $\mathbb Z$. The tower $\mathbb Z\to R\to E$ makes it integral over $R$. The integral-element image theorem in the actual fraction field then places it in $R$. The fraction-field premise cannot be replaced by an arbitrary ambient number field.

## Depends on

- [Integral closure of ℤ in a field and the ring of integers of a number field](../ring-of-integers.md)

## Proof depends on

- [Integrality over an intermediate base](../../../../RingTheory/integral-extensions/integral-closure-and-integrally-closed-rings/fraction-fields-and-integral-elements/integrality-over-an-intermediate-base.md)
- [Integral elements lie in the normal base ring](../../../../RingTheory/integral-extensions/integral-closure-and-integrally-closed-rings/fraction-fields-and-integral-elements/integral-element-in-fraction-ring-image.md)

## Sources

- Mathlib 4 at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [checked source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/IntegralClosure/IntegrallyClosed.lean#L244), IsIntegrallyClosed.algebraMap_eq_of_integral, with IsIntegral.tower_top at IsIntegral.Basic161.
