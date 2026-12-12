/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.KFibonacciLagrangeInversionHasSumChooseDivTwoPowKFibonacciRoot
import Mathlib.Tactic.NormNum
import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Tests for the binomial series at the `k`-Fibonacci root

Specialize the series to the golden ratio with positive and negative integer parameters.
The negative parameter includes a nonzero term with negative upper binomial index.

## References

Bakir Farhi, *Some Applications of the Lagrange Inversion Formula for the
k-Fibonacci Numbers*, Journal of Integer Sequences 27 (2024), Article 24.1.1
(arXiv `2307.14763`), Theorem 6 (`jis-2024-24.1.1-thm-6`).
-/

namespace MathlibExtTest.NumberTheory.KFibonacciLagrangeInversionHasSumChooseDivTwoPowKFibonacciRoot

example : (∑' ℓ : ℕ, ((3 * ℓ + 2).choose ℓ : ℝ) / 2 ^ (3 * ℓ)) =
    8 / (Real.goldenRatio ^ 2 * (3 * Real.goldenRatio - 4)) := by
  have hroot : Real.goldenRatio ^ 2 = ∑ i ∈ Finset.range 2, Real.goldenRatio ^ i := by
    simp [Finset.sum_range_succ, Real.goldenRatio_sq, add_comm]
  have h := MetaMathlibExt.hasSum_choose_div_two_pow_kFibonacci_root 2 (by decide)
    2 Real.goldenRatio Real.goldenRatio_pos hroot
  have hfun : (fun ℓ : ℕ =>
      ((Ring.choose (((2 + 1) * ℓ : ℕ) + (2 : ℤ)) ℓ : ℤ) : ℝ) / 2 ^ ((2 + 1) * ℓ)) =
      (fun ℓ : ℕ => ((3 * ℓ + 2).choose ℓ : ℝ) / 2 ^ (3 * ℓ)) := by
    funext ℓ
    norm_num only [Nat.reduceAdd]
    have ht : ((3 * ℓ : ℕ) : ℤ) + 2 = ((3 * ℓ + 2 : ℕ) : ℤ) := by omega
    rw [ht, Ring.choose_natCast, Int.cast_natCast]
  rw [hfun] at h
  convert h.tsum_eq using 1
  norm_num [zpow_neg, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

example : (∑' ℓ : ℕ,
    ((Ring.choose ((3 * ℓ : ℕ) - (4 : ℤ)) ℓ : ℤ) : ℝ) / 2 ^ (3 * ℓ)) =
      Real.goldenRatio ^ 4 / (8 * (3 * Real.goldenRatio - 4)) := by
  have hroot : Real.goldenRatio ^ 2 = ∑ i ∈ Finset.range 2, Real.goldenRatio ^ i := by
    simp [Finset.sum_range_succ, Real.goldenRatio_sq, add_comm]
  have h := MetaMathlibExt.hasSum_choose_div_two_pow_kFibonacci_root 2 (by decide)
    (-4) Real.goldenRatio Real.goldenRatio_pos hroot
  convert h.tsum_eq using 1 <;>
    norm_num [zpow_neg, div_eq_mul_inv, sub_eq_add_neg, mul_comm, mul_left_comm, mul_assoc]

end MathlibExtTest.NumberTheory.KFibonacciLagrangeInversionHasSumChooseDivTwoPowKFibonacciRoot
