# Bounds on sums of squares over real power series fraction fields

For an integer $n\geq 1$, let $A=\mathbb R[[x_1,\ldots,x_n]]$ be the ring of formal power series in $n$ variables. Take $K=\operatorname{Frac}(A)$: an element of $K$ is a quotient of two such series with nonzero denominator.

1. If an element of $K$ is a finite sum of squares in $K$, it can be written using at most $2^{n-1}$ squares in $K$.
2. Let $F/K$ be any finite field extension that is not formally real. Then $-1$ can be written using at most $2^{n-1}$ squares in $F$.

The first bound is on the *Pythagoras number* of $K$: it bounds the length of a representation for every element already expressible as a sum of squares. The second is on the *level* of $F$: it bounds the length needed for the one element $-1$.

## Depends on

- [Finite sums of squares](sum-of-squares.md) defines the representations counted in both bounds; [When a field admits an order](field-orderability.md) identifies failure of formal reality with representability of $-1$ as a sum of squares.
- [Fraction classes of an integral domain form a field](../integral-domains-and-fields-of-fractions/fraction-classes-form-a-field.md): $K$ is the fraction field of the multivariate formal power series ring itself, not an iterated Laurent series field (Benoist, v2, p. 2).
- [Degree of a field extension](../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/degree-of-a-field-extension.md): $F$ is a field extension of $K$, and it is finite when its degree is finite.
- [Finite-dimensional vector space](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md): finiteness of $F/K$ means finite dimension as a $K$-vector space; the Pythagoras number and the level are defined by Benoist in the introduction (v2, p. 1).

## Proof depends on

- [Multivariable power series over a regular local ring are regular local](../../../RingTheory/local-rings/regular-local-rings/mv-power-series-fin.md) supplies regularity, and [Krull dimension of a power series ring](../../../RingTheory/local-rings/regular-local-rings/power-series-over-a-regular-local-ring/ring-krull-dim-power-series.md) gives dimension $n$ by adjoining one series variable at a time.
- [Adic completeness of multivariate power series](../../../RingTheory/local-rings/adic-and-derived-completion/adic-completion/is-adic-complete-maximal-ideal.md) gives completeness for the maximal ideal of $A$, as required by [Complete local rings are Henselian](../../../RingTheory/valuation-rings/henselian-rings-and-hensel-s-lemma/of-is-adic-complete-maximal-ideal.md).
- Benoist, Theorem 0.2 and the specialization immediately following it (v2, p. 2), apply to the excellent local domain $A$ with residue field $\mathbb R$; the cohomological $2$-dimension of $\mathbb R(\sqrt{-1})$ is zero.
- Part (iii) of Theorem 0.2 supplies the Pythagoras bound on $K$, while part (i) supplies the level bound for a finite non-formally-real extension, whose transcendence degree over $K$ is zero (v2, §§2.2–2.3, pp. 5–7).

## Expansion

Formalize the two bounds of Benoist's Theorem 0.1, using the fraction field of the multivariate power series ring in both parts.

## Sources

- Olivier Benoist, [*Sums of squares in function fields over Henselian local fields*](https://doi.org/10.1007/s00208-019-01935-z), *Mathematische Annalen* **376** (2020), 683–692. Locators for [arXiv:1905.11665v2](https://arxiv.org/pdf/1905.11665v2): introduction and Theorem 0.1(i)–(ii), p. 1; specialization of Theorem 0.2, p. 2; proofs of Theorem 0.2(i) and (iii), §§2.2–2.3, pp. 5–7.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MvPowerSeries](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPowerSeries/Basic.lean#L85 "MvPowerSeries"), [FractionRing](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Localization/FractionRing.lean#L744 "FractionRing") and [FiniteDimensional](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/FiniteDimensional/Defs.lean#L74 "FiniteDimensional"), for the three underlying constructions, not the bounds.
