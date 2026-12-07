/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Data.Rat.Defs
public import MathlibExt.NumberTheory.PrimitivePrimeDivisorPowAddOne
public import MathlibExt.NumberTheory.PrimitivePrimeDivisorPowSubOne
public import MathlibExt.NumberTheory.ArithmeticFunction.BiunitaryFortyOne
public import MathlibExt.NumberTheory.ArithmeticFunction.BiunitaryDivisorParity
public import MathlibExt.NumberTheory.ArithmeticFunction.BiunitaryTriperfect
public import MathlibExt.NumberTheory.ArithmeticFunction.BiunitaryTriperfectFactorizationTwoNeSixOfBiunitaryTriperfect
public import MathlibExt.NumberTheory.ArithmeticFunction.BiunitaryTriperfectNotFiveDvdOfFactorizationTwoEqFour
public import MathlibExt.NumberTheory.ArithmeticFunction.BiunitaryTriperfectExistsPrimeGeFiveDvdSigmaBiunitaryPrimePow
public import MathlibExt.NumberTheory.ArithmeticFunction.BiunitaryTriperfectEq2160OfFactorizationTwoEqFour
public import MathlibExt.NumberTheory.ArithmeticFunction.BiunitaryPrimeDivisorGeSeven
public import MathlibExt.NumberTheory.ArithmeticFunction.BiunitaryDivisorPowerOfTwo
public import MathlibExt.NumberTheory.ArithmeticFunction.BiunitaryTriperfectSigmaBiunitaryTwoPowCases

/-!
# Biunitary triperfect numbers divisible by `27`

Statements from Tomohiro Yamada, *Determining all Biunitary Triperfect Numbers of a Certain
Form*, Journal of Integer Sequences 28 (2025), Article 25.4.5.
`MetaMathlibExt.four_le_factorization_two_of_biunitaryTriperfect` is in
`MathlibExt.NumberTheory.ArithmeticFunction.BiunitaryTriperfect`.
`MetaMathlibExt.sigmaBiunitary_two_pow_cases` is in
`MathlibExt.NumberTheory.ArithmeticFunction.BiunitaryTriperfectSigmaBiunitaryTwoPowCases`.

Following Wall (as quoted in the paper's introduction), a divisor `d` of `n` is biunitary when
`gcd₁(d, n / d) = 1`, where `gcd₁(a, b)` is the greatest common unitary divisor of `a` and `b`
(a unitary divisor of `a` is a divisor `d` with `gcd(d, a / d) = 1`, `Nat.unitaryDivisors`).
The paper's `σ**(n)` is `MetaMathlibExt.sigmaBiunitary n` (with `gcd₁` and the biunitary
divisors in `MathlibExt.NumberTheory.ArithmeticFunction.BiunitaryDivisor`), and `ω(n)` is
`n.primeFactors.card`.
Exponents are written with `Nat.factorization`: `2 ^ e ∥ N` is `N.factorization 2 = e`.

Lemmas 2.3 and 2.4 (Bang–Zsigmondy) use `IntegerSequence.IsPrimitivePrimeDivisor`, whose
earlier indices are `1 ≤ m < n`. The existence half of Lemma 2.3 is already proved as
`MetaMathlibExt.bangZsigmondy_exists_primitivePrimeDivisor` (with `b = 1`), so only its
congruence half is stated here.

Lemma 2.7 (III) (two distinct prime factors `≥ 127` of `σ**(3^f)` for `f ≥ 18` or
`f ∈ {13, 14}`) is not stated: it is false as printed for `f = 19, 20, 23, 24`, e.g.
`σ**(3^19) = 1743392200 = 2³ · 5² · 11² · 61 · 1181`. The paper's proofs of Theorem 1.1 and
Lemma 3.7 invoke it, so those statements are recorded as claimed, not as checked proofs.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **The only biunitary triperfect number divisible by $27$ is $2160$.** For every positive
integer $N$ divisible by $27$, $\sigma^{**}(N) = 3N$ if and only if $N = 2160$, where
$\sigma^{**}$ is the biunitary divisor sum.

Source: Tomohiro Yamada, *Determining all Biunitary Triperfect Numbers of a Certain Form*,
Journal of Integer Sequences 28 (2025), Article 25.4.5, Theorem 1 (`jis-2025-25.4.5-thm-1`). -/
public theorem_wanted sigmaBiunitary_eq_three_mul_iff_of_twentySeven_dvd (N : ℕ) (hN : 0 < N)
    (h27 : 27 ∣ N) : sigmaBiunitary N = 3 * N ↔ N = 2160

end

end MetaMathlibExt
