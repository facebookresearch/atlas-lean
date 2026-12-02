/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Farey fractions with equal numerators

Statements from Rogelio Tomás García, "Farey
Fractions with Equal Numerators and the Rank of Unit
Fractions", *INTEGERS* 24 (2024), Article A63
(<https://math.colgate.edu/~integers/vol24.html>).

`fareyNumeratorCount n h` is the paper's `N_n(h)`:
the number of fractions of the Farey sequence `F_n`
with numerator `h`, i.e. denominators `h ≤ b ≤ n`
coprime to `h`. Lemma 1's endpoint conventions and
Theorem 1's formula were pinned by brute force over
small parameters (the count in `(1/k, 1/(k-1)]`
requires the strict lower endpoint as soon as
`n > k*h - 1`).

`fareyNumeratorCountBelow n h x` is the paper's
`N_n^x(h)` (numerator `h`, value below `x`) and
`fareyRank n x` is `I_n(x)`, the number of fractions
of `F_n` (with `0/1` excluded) strictly below `x`.
`Φ(m) = ∑_{j ≤ m} φ(j)` is written out as a sum.
Theorem 2 and Corollaries 1-8 were checked against
the journal PDF and by exact brute force for `n < 26`.
Corollary 7 is false as printed for `k = 1` or
`h ≤ 2` and is stated with the hypotheses `1 < k`,
`2 < h` of Lemma 1, which its proof invokes.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Floor
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.Divisors
public import MathlibExt.NumberTheory.Farey
public import MathlibExt.NumberTheory.FareyNumerator
public import MathlibExt.NumberTheory.FareyNumeratorFormula
public import MathlibExt.NumberTheory.FareyNumeratorPeriod
public import MathlibExt.NumberTheory.FareyNumeratorPrimePow
public import MathlibExt.NumberTheory.FareyNumeratorSum
public import MathlibExt.NumberTheory.FareyNumeratorCountTwoMul
public import MathlibExt.NumberTheory.FareyRankInvFormula
public import MathlibExt.NumberTheory.FareyRankTwoDivPeriod

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.NumberTheory.FareyNumeratorWanted


/-- `F_5` has `1/5, 1/4, 1/3, 2/5` below `1/2`, so
`I_5(1/2) = 4`.

Source: Rogelio Tomás García, "Farey Fractions with
Equal Numerators and the Rank of Unit Fractions",
INTEGERS 24 (2024), Article A63, Section 1 (the
listing of `F_5`). -/
theorem fareyRank_five_half : fareyRank 5 (1 / 2) = 4 := by
  decide +kernel


/-- **Corollary 8**, first part: for odd `k` with
`n ≥ k > 2`, with `q = ⌊2n/k⌋`,
`I_n(2/k) = n ∑_{j ≤ q} φ(j)/j - (k/2) Φ(q)
  - ∑_{j ≤ q} ∑_{d ∣ j} μ(d) {n/d}`.

Source: Rogelio Tomás García, "Farey Fractions with
Equal Numerators and the Rank of Unit Fractions",
INTEGERS 24 (2024), Article A63, Corollary 8. -/
theorem_wanted fareyRank_two_div_formula (k n : ℕ)
    (hk : Odd k) (hk2 : 2 < k) (hkn : k ≤ n) :
    (fareyRank n (2 / (k : ℚ)) : ℚ) =
      (n : ℚ) * ∑ j ∈ Finset.Icc 1 (2 * n / k), (Nat.totient j : ℚ) / j -
        (k : ℚ) / 2 * ∑ j ∈ Finset.Icc 1 (2 * n / k), (Nat.totient j : ℚ) -
        ∑ j ∈ Finset.Icc 1 (2 * n / k), ∑ d ∈ j.divisors,
          (ArithmeticFunction.moebius d : ℚ) * (((n % d : ℕ) : ℚ) / d)


end MathlibExt.NumberTheory.FareyNumeratorWanted
