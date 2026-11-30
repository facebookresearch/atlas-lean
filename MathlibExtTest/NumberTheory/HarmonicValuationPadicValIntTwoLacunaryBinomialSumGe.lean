/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.HarmonicValuationPadicValIntTwoLacunaryBinomialSumGe
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Data.Nat.Choose.Basic
import MathlibExt.NumberTheory.HarmonicValuation

/-!
# Tests for the `2`-adic valuation of lacunary binomial sums

Theorem 7 of Lengyel's *On the 2-Adic Valuation of Differences of Harmonic
Numbers* on two non-degenerate instances: `a = 2, b = 1, n = 5, N = 8`
(two terms, `ν₂(N) = 3 > 2 = ⌊log₂ n⌋`, bound `2`) and `a = 1, b = 2`,
`n = 4, N = 12` (four terms, `ν₂(N) = 2 = ⌊log₂ n⌋`, bound `2`).
-/

@[expose] public section

namespace MathlibExtTest.NumberTheory.HarmonicValuationPadicValIntTwoLacunaryBinomialSumGe

open MetaMathlibExt

/-- Theorem 7 at `a = 2, b = 1, n = 5, N = 8`: two terms and
`ν₂(8) = 3 > 2 = ⌊log₂ 5⌋`, so the bound is `3 - 2 + 1 = 2`. -/
example : (2 : ℤ) ≤ padicValInt 2 (∑ m ∈ Finset.Icc 1 (5 / 2),
    (((5 + 8).choose (2 * m) : ℤ) - ((5).choose (2 * m) : ℤ)) * 2 ^ (1 * m)) := by
  have e5 : Nat.log 2 5 = 2 := by decide
  have e8 : padicValNat 2 8 = 3 := by
    have := Fact.mk Nat.prime_two
    rw [Nat.padicValNat_def, show (8 : ℕ) = 2 ^ 3 from rfl, Nat.multiplicity_prime_pow]
  have hv : Nat.log 2 5 ≤ padicValNat 2 8 := by omega
  have h := padicValInt_two_lacunary_binomial_sum_ge 2 1 5 8 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hv
  rw [e8, e5] at h
  exact h

/-- Theorem 7 at `a = 1, b = 2, n = 4, N = 12`: four terms and
`ν₂(12) = 2 = ⌊log₂ 4⌋`, so the bound is `2 - 2 + 2 = 2`. -/
example : (2 : ℤ) ≤ padicValInt 2 (∑ m ∈ Finset.Icc 1 (4 / 1),
    (((4 + 12).choose (1 * m) : ℤ) - ((4).choose (1 * m) : ℤ)) * 2 ^ (2 * m)) := by
  have e4 : Nat.log 2 4 = 2 := by decide
  have e12 : padicValNat 2 12 = 2 := by
    have h2 := Fact.mk Nat.prime_two
    have h3 := Fact.mk Nat.prime_three
    rw [Nat.padicValNat_def, show (12 : ℕ) = 2 ^ 2 * 3 ^ 1 from rfl,
      multiplicity_mul_pow_left 2 1 (show (2 : ℕ) ≠ 3 by norm_num)]
  have hv : Nat.log 2 4 ≤ padicValNat 2 12 := by omega
  have h := padicValInt_two_lacunary_binomial_sum_ge 1 2 4 12 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hv
  rw [e12, e4] at h
  exact h

end MathlibExtTest.NumberTheory.HarmonicValuationPadicValIntTwoLacunaryBinomialSumGe
