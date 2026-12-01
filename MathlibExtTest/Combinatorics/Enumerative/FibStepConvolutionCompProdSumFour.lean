/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import MathlibExt.Combinatorics.Enumerative.FibStepConvolutionCompProdSumEven

/-! # Tests for the four-fold convolution of orders 2, 3, 4 and 5 -/

namespace MathlibExtTest.Combinatorics.Enumerative.FibStepConvolutionCompProdSumFour

open MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted PowerSeries

private lemma cast_fibStep_eq_coeff (m n : ℕ) :
    (fibStep m n : ℚ) = coeff n (fibStepGF m) := by
  simpa using (coeff_X_pow_mul_fibStepGF m 0 n).symm

-- The denominator identity gives a computation rule using only strictly lower degrees.
private lemma coeff_fibStepGF_recurrence (m n : ℕ) :
    coeff n (fibStepGF m) = (if n = 1 then 1 else 0) +
      ∑ j ∈ Finset.Icc 1 m, coeff n (X ^ j * fibStepGF m) := by
  have h := congrArg (coeff n (R := ℚ)) (one_sub_sum_X_pow_mul_fibStepGF m)
  simp only [sub_mul, one_mul, Finset.sum_mul, map_sub, map_sum, coeff_X] at h
  exact sub_eq_iff_eq_add.mp h

private lemma constantCoeff_fibStepGF (m : ℕ) : constantCoeff (fibStepGF m) = 0 := by
  have h := congrArg (constantCoeff (R := ℚ)) (one_sub_sum_X_pow_mul_fibStepGF m)
  have hs : (∑ j ∈ Finset.Icc 1 m, constantCoeff ((X : PowerSeries ℚ) ^ j)) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hj₀ : j ≠ 0 := by have := (Finset.mem_Icc.mp hj).1; omega
    rw [map_pow, constantCoeff_X, zero_pow hj₀]
  simpa only [map_mul, map_sub, map_sum, map_one, hs, sub_zero, one_mul, constantCoeff_X] using h

-- Enumerate the finite denominator and evaluate the shifts before applying the rule again.
local macro "compute_fib_coefficients" : tactic =>
  `(tactic| repeat
    rw [coeff_fibStepGF_recurrence]
    norm_num [Finset.sum_Icc_succ_top, coeff_X_pow_mul', constantCoeff_fibStepGF])

-- At n = 8, every composition of 3 has a zero part.
example : 2 * compProdSum (fun (i : Fin 4) k => fibStep (![2, 3, 4, 5] i) k) 3 = 0 := by
  apply Int.cast_injective (α := ℚ)
  push_cast
  rw [coeff_compProdSum_fibStep, Fin.prod_univ_four]
  change 2 * coeff 3 (fibStepGF 2 * fibStepGF 3 * fibStepGF 4 * fibStepGF 5) = 0
  norm_num [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    constantCoeff_fibStepGF]

example : fibStep 5 12 - fibStep 5 11 + fibStep 5 10 + fibStep 3 11 + fibStep 3 9 -
    fibStep 2 8 - 2 * fibStep 4 11 - 2 * fibStep 4 9 = 0 := by
  apply Int.cast_injective (α := ℚ)
  push_cast
  simp only [cast_fibStep_eq_coeff]
  compute_fib_coefficients

-- At n = 9, only the composition (1, 1, 1, 1) contributes.
example : 2 * compProdSum (fun (i : Fin 4) k => fibStep (![2, 3, 4, 5] i) k) 4 = 2 := by
  apply Int.cast_injective (α := ℚ)
  push_cast
  rw [coeff_compProdSum_fibStep, Fin.prod_univ_four]
  change 2 * coeff 4 (fibStepGF 2 * fibStepGF 3 * fibStepGF 4 * fibStepGF 5) = 2
  norm_num [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    constantCoeff_fibStepGF]
  compute_fib_coefficients

private lemma rhs_at_nine : fibStep 5 13 - fibStep 5 12 + fibStep 5 11 +
    fibStep 3 12 + fibStep 3 10 - fibStep 2 9 - 2 * fibStep 4 12 - 2 * fibStep 4 10 = 2 := by
  apply Int.cast_injective (α := ℚ)
  push_cast
  simp only [cast_fibStep_eq_coeff]
  compute_fib_coefficients

-- Client: the theorem gives the independently checked value at n = 9.
example : 2 * compProdSum (fun i k => ![fibStep 2, fibStep 3, fibStep 4, fibStep 5] i k) 4 = 2 :=
  (two_mul_compProdSum_four 9 (by decide)).trans rhs_at_nine

end MathlibExtTest.Combinatorics.Enumerative.FibStepConvolutionCompProdSumFour
