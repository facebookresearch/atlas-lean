/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.KFibonacciLagrangeInversionHasSumBinomialSeriesKFibonacciAsymptotic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Tests for the difference binomial series at the k-Fibonacci root

The golden-ratio specializations at `n = 2` and `n = 0` give explicit sums; the positive
index also gives summability.

## References

* Bakir Farhi, *Some Applications of the Lagrange Inversion Formula for the
  k-Fibonacci Numbers*, Journal of Integer Sequences 27 (2024), Article 24.1.1,
  Theorem 8 (`jis-2024-24.1.1-thm-8`), with `As_n^{(k)}` from equation (8).
-/

namespace MathlibExtTest.NumberTheory

namespace KFibonacciLagrangeInversionHasSumBinomialSeriesKFibonacciAsymptotic

private lemma golden_root : Real.goldenRatio ^ 2 =
    ∑ i ∈ Finset.range 2, Real.goldenRatio ^ i := by
  simp [Finset.sum_range_succ, add_comm]

private lemma golden_denominator_ne_zero : 3 * Real.goldenRatio - 4 ≠ 0 := by
  intro h
  nlinarith [Real.goldenRatio_sq]

example : HasSum (fun ℓ : ℕ =>
    ((Ring.choose ((3 * ℓ : ℕ) - (2 : ℤ)) ℓ -
      (if ℓ = 0 then 0 else Ring.choose ((3 * ℓ : ℕ) - (2 : ℤ)) (ℓ - 1)) : ℤ) : ℝ) /
      2 ^ (3 * ℓ)) ((3 * Real.goldenRatio + 1) / 5) := by
  have h := MetaMathlibExt.hasSum_binomial_series_kFibonacci_asymptotic 2 2
    (by decide) (by decide) Real.goldenRatio Real.goldenRatio_pos golden_root
  have hv : (Real.goldenRatio - 1) / (3 * Real.goldenRatio - 4) * Real.goldenRatio =
      (3 * Real.goldenRatio + 1) / 5 := by
    generalize hφ : Real.goldenRatio = φ
    have hsq : φ ^ 2 = φ + 1 := by rw [← hφ]; exact Real.goldenRatio_sq
    have hden : 3 * φ - 4 ≠ 0 := by rw [← hφ]; exact golden_denominator_ne_zero
    have hden' : φ * 3 - 4 ≠ 0 := by simpa only [mul_comm] using hden
    field_simp [hden']
    nlinarith [hsq]
  norm_num only [Nat.reduceAdd, Nat.cast_ofNat, Int.reduceSub, zpow_zero, zpow_one,
    one_mul] at h
  rw [hv] at h
  exact h

example : HasSum (fun ℓ : ℕ => (2 : ℝ) ^ (-2 : ℤ) *
    ((Ring.choose ((3 * ℓ : ℕ) - (0 : ℤ)) ℓ -
      (if ℓ = 0 then 0 else Ring.choose ((3 * ℓ : ℕ) - (0 : ℤ)) (ℓ - 1)) : ℤ) : ℝ) /
      2 ^ (3 * ℓ)) ((2 * Real.goldenRatio - 1) / 5) := by
  have h := MetaMathlibExt.hasSum_binomial_series_kFibonacci_asymptotic 2 0
    (by decide) (by decide) Real.goldenRatio Real.goldenRatio_pos golden_root
  have hv : (Real.goldenRatio - 1) / (3 * Real.goldenRatio - 4) * Real.goldenRatio⁻¹ =
      (2 * Real.goldenRatio - 1) / 5 := by
    generalize hφ : Real.goldenRatio = φ
    have hsq : φ ^ 2 = φ + 1 := by rw [← hφ]; exact Real.goldenRatio_sq
    have hden : 3 * φ - 4 ≠ 0 := by rw [← hφ]; exact golden_denominator_ne_zero
    have hden' : φ * 3 - 4 ≠ 0 := by simpa only [mul_comm] using hden
    have hφ0 : φ ≠ 0 := by rw [← hφ]; exact Real.goldenRatio_ne_zero
    have hcube : φ ^ 3 = 2 * φ + 1 := by
      nlinarith [congrArg (fun a : ℝ => a * φ) hsq]
    field_simp [hden', hφ0]
    nlinarith [hsq, hcube]
  norm_num only [Nat.reduceAdd, Nat.cast_ofNat, Int.reduceSub, zpow_neg_one] at h
  rw [hv] at h
  convert h using 1
  funext ℓ
  norm_num

example : Summable (fun ℓ : ℕ =>
    ((Ring.choose ((3 * ℓ : ℕ) - (2 : ℤ)) ℓ -
      (if ℓ = 0 then 0 else Ring.choose ((3 * ℓ : ℕ) - (2 : ℤ)) (ℓ - 1)) : ℤ) : ℝ) /
      2 ^ (3 * ℓ)) := by
  have h := MetaMathlibExt.hasSum_binomial_series_kFibonacci_asymptotic 2 2
    (by decide) (by decide) Real.goldenRatio Real.goldenRatio_pos golden_root
  simpa only [Nat.reduceAdd, Nat.cast_ofNat, Int.reduceSub,
    zpow_zero, one_mul] using h.summable

end KFibonacciLagrangeInversionHasSumBinomialSeriesKFibonacciAsymptotic

end MathlibExtTest.NumberTheory
