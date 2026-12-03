/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.FibStepConvolutionCompProdSumEven
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.IntervalCases

/-! # Tests for `MathlibExt.Combinatorics.Enumerative.FibStepConvolutionCompProdSumEven` -/

namespace MathlibExtTest.Combinatorics.Enumerative.FibStepConvolutionCompProdSumEven

open MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted PowerSeries

/-- **Small Fibonacci step coefficients.** For orders 1 through 5 and degrees through 10,
the coefficients are checked against the table obtained by summing the preceding terms. -/
public lemma coeff_fibStepGF_small (m n : ℕ) (hm : 1 ≤ m) (hm' : m ≤ 5) (hn : n ≤ 10) :
    let values : List (List ℚ) :=
      [[0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
       [0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55],
       [0, 1, 1, 2, 4, 7, 13, 24, 44, 81, 149],
       [0, 1, 1, 2, 4, 8, 15, 29, 56, 108, 208],
       [0, 1, 1, 2, 4, 8, 16, 31, 61, 120, 236]]
    coeff n (fibStepGF m) = (values.getD (m - 1) []).getD n 0 := by
  intro values
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have h := congrArg (coeff n (R := ℚ)) (one_sub_sum_X_pow_mul_fibStepGF m)
    simp only [sub_mul, one_mul, Finset.sum_mul, map_sub, map_sum, coeff_X, coeff_X_pow_mul'] at h
    rw [sub_eq_iff_eq_add.mp h]
    calc
      _ = (if n = 1 then 1 else 0) + ∑ j ∈ Finset.Icc 1 m,
          (if j ≤ n then (values.getD (m - 1) []).getD (n - j) 0 else 0) := by
        congr 1
        apply Finset.sum_congr rfl
        intro j hj
        have hj₁ := (Finset.mem_Icc.mp hj).1
        by_cases hjn : j ≤ n
        · rw [ite_eq_left hjn, ite_eq_left hjn, ih (n - j) (by omega) (by omega)]
        · rw [ite_eq_right hjn, ite_eq_right hjn]
      _ = _ := by
        interval_cases m <;> interval_cases n <;>
          norm_num [Finset.sum_Icc_succ_top, values, List.getD]

local macro "compute_small_convolution" : tactic =>
  `(tactic| (
    apply Int.cast_injective (α := ℚ)
    push_cast
    simp only [cast_compProdSum_fibStep, Fin.prod_univ_two, Fin.prod_univ_four]
    norm_num [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, coeff_fibStepGF_small, List.getD]))

-- At degree 2 the only positive composition for orders 2 and 3 is (1, 1).
example : compProdSum (fun (j : Fin 2) k => fibStep (2 + j.val) k) 2 = 1 := by
  compute_small_convolution

-- At degree 3 both positive compositions for orders 2 and 3 contribute 1.
example : compProdSum (fun (j : Fin 2) k => fibStep (2 + j.val) k) 3 = 2 := by
  compute_small_convolution

-- At degree 4, only (1, 1, 1, 1) contributes for these four consecutive orders.
example : compProdSum (fun (j : Fin 4) k => fibStep (1 + j.val) k) 4 = 1 := by
  compute_small_convolution

-- l = 2, m = 2, n = 10: two consecutive pairs above the shift.
example : compProdSum (fun (j : Fin 4) k => fibStep (2 + j.val) k) 4 = 1 := by
  compute_small_convolution

end MathlibExtTest.Combinatorics.Enumerative.FibStepConvolutionCompProdSumEven
