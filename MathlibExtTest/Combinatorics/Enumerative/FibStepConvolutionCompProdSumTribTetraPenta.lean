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
import Mathlib.Tactic.IntervalCases
import MathlibExt.Combinatorics.Enumerative.FibStepConvolutionCompProdSumEven

/-! # Tests for the tribonacci–tetranacci–pentanacci triple convolution -/

namespace MathlibExtTest.Combinatorics.Enumerative.FibStepConvolutionCompProdSumTribTetraPenta

open MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted
open MathlibExt.Combinatorics.Enumerative.FibStepConvolutionCompProdSumEven PowerSeries

-- Values obtained by summing the preceding 3, 4, or 5 entries, starting with 0 and 1.
private def expectedCoeff (m n : ℕ) : ℚ :=
  (if m = 3 then [0, 1, 1, 2, 4, 7, 13, 24, 44, 81, 149]
    else if m = 4 then [0, 1, 1, 2, 4, 8, 15, 29, 56, 108, 208]
    else [0, 1, 1, 2, 4, 8, 16, 31, 61, 120, 236]).getD n 0

-- Check these values degree by degree using the public denominator equation.
private lemma coeff_eq_expected (m n : ℕ) (hm : 3 ≤ m) (hm' : m ≤ 5) (hn : n ≤ 10) :
    coeff n (fibStepGF m) = expectedCoeff m n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have h := congrArg (coeff n (R := ℚ)) (one_sub_sum_X_pow_mul_fibStepGF m)
    simp only [sub_mul, one_mul, Finset.sum_mul, map_sub, map_sum, coeff_X, coeff_X_pow_mul'] at h
    rw [sub_eq_iff_eq_add.mp h]
    calc
      _ = (if n = 1 then 1 else 0) + ∑ j ∈ Finset.Icc 1 m,
          (if j ≤ n then expectedCoeff m (n - j) else 0) := by
        congr 1
        apply Finset.sum_congr rfl
        intro j hj
        have hj₁ := (Finset.mem_Icc.mp hj).1
        by_cases hjn : j ≤ n
        · rw [ite_eq_left hjn, ite_eq_left hjn, ih (n - j) (by omega) (by omega)]
        · rw [ite_eq_right hjn, ite_eq_right hjn]
      _ = _ := by
        interval_cases m <;> interval_cases n <;>
          norm_num [Finset.sum_Icc_succ_top, expectedCoeff, List.getD]

-- Only the composition (1, 1, 1) contributes at degree 3; none do at degree 2.
example (t : ℕ) (ht : t = 2 ∨ t = 3) :
    2 * compProdSum (fun (i : Fin 3) k => fibStep (![3, 4, 5] i) k) t =
      if t = 2 then 0 else 2 := by
  rcases ht with rfl | rfl <;>
    apply Int.cast_injective (α := ℚ) <;> push_cast <;>
    rw [cast_compProdSum_fibStep, Fin.prod_univ_three] <;>
    norm_num [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, coeff_eq_expected, expectedCoeff, List.getD]

-- Compute the other side independently of the convolution.
private lemma rhs_at_nine_or_ten (n : ℕ) (hn : n = 9 ∨ n = 10) :
    fibStep 5 n + fibStep 5 (n - 2) + fibStep 5 (n - 4) +
      fibStep 3 n - fibStep 3 (n - 2) - 2 * fibStep 4 n = if n = 9 then 0 else 2 := by
  have h (m k : ℕ) (hm : 3 ≤ m) (hm' : m ≤ 5) (hk : k ≤ 10) :
      (fibStep m k : ℚ) = expectedCoeff m k := by
    rw [← coeff_eq_expected m k hm hm' hk]
    simpa using (coeff_X_pow_mul_fibStepGF m 0 k).symm
  rcases hn with rfl | rfl <;>
    apply Int.cast_injective (α := ℚ) <;> push_cast <;>
    norm_num [h, expectedCoeff, List.getD]

-- Client: the theorem gives the independently checked value at n = 10.
example : 2 * compProdSum (fun i k => ![fibStep 3, fibStep 4, fibStep 5] i k) 3 = 2 :=
  (two_mul_compProdSum_trib_tetra_penta 10 (by decide)).trans (rhs_at_nine_or_ten 10 (Or.inr rfl))

end MathlibExtTest.Combinatorics.Enumerative.FibStepConvolutionCompProdSumTribTetraPenta
