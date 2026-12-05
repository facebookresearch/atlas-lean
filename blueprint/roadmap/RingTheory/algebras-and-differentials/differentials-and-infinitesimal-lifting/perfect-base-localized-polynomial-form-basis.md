# Absolute forms on localized polynomial algebras over a perfect field

Let k be a perfect field of characteristic p and A a localization of k[x_1,...,x_N]. The absolute differential module of A is free on dx_i; its q-th exterior forms are free on ordered q-fold wedges dx_I.

## Proof sketch

Every absolute derivation kills k because each element of k is a p-th power. Thus the universal absolute module is the relative module over k. Polynomial derivations are determined freely by the values on x_i; localization extends each derivation uniquely using d(s^−1)=−s^−2 ds. The exterior-power basis then gives the asserted form basis.

## Depends on

- [Module of Kähler differentials](module-of-kahler-differentials.md)

## Proof depends on

- [Absolute differentials of perfect characteristic-p algebras](perfect-characteristic-p-differentials-vanish.md)
- [The differential basis of a polynomial algebra](polynomial-kaehler-differential-basis.md)
- [Localization of the differential module](localization-kaehler-differentials.md)
- [The basis of an exterior power](../../../LinearAlgebra/multilinear-algebra/tensor-algebras/exterior-algebra/exterior-power-basis.md)

## Sources

- Geisser–Levine, The K-theory of fields in characteristic p, Inventiones Mathematicae 139 (2000), 459–493 — [source edition](https://doi.org/10.1007/s002220050014), Section2 and the basis/coordinate expansion in Proposition 7.2, pp. 487–488.
- Mathlib, pinned fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Kaehler/Polynomial.lean), Polynomial basis 62–65; localization base change in Etale/Kaehler.lean 57–64.
