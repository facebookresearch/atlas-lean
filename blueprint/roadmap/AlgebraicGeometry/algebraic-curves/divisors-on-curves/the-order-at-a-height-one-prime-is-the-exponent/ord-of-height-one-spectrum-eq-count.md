# The order of a function at a prime is its exponent in the principal ideal

Let `K` be a
field, `R` a Dedekind domain that is a `K`-algebra, `F` the fraction field of `R`, with compatible
`K`-algebra structure, `w` a height-one prime of `R`, and `f ≠ 0` in `F`. The order of `f` at the
place `AlgebraicCurve.Place.ofHeightOneSpectrum w` is the exponent of `w` in the principal
fractional ideal `(f)`: both are `-log` of the `w`-adic valuation of `f` (the first by
`AlgebraicCurve.Place.ord_ofHeightOneSpectrum_eq_neg_log`, the second by
`IsDedekindDomain.FiniteAdeleRing.count_spanSingleton_eq_neg_log_valuation`).
