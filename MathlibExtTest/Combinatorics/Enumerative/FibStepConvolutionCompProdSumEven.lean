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
import MathlibExt.Combinatorics.Enumerative.FibStepConvolutionSumFibStepMulAdd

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

-- Five positive indices are needed; only (1, 1, 1, 1, 1) contributes at degree 5.
example (n : ℕ) (hn : n = 7 ∨ n = 9) :
    compProdSum (fun (i : Fin 5) k => fibStep (1 + i.val) k) (n - 4) =
      if n = 7 then 0 else 1 := by
  rcases hn with rfl | rfl <;>
    apply Int.cast_injective (α := ℚ) <;> push_cast <;>
    rw [cast_compProdSum_fibStep, Fin.prod_univ_succ, Fin.prod_univ_four] <;>
    norm_num [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, coeff_fibStepGF_small, List.getD]

-- The two difference factors first contribute at degrees 3 and 5, respectively.
private lemma odd_rhs_at_seven_or_nine (n : ℕ) (hn : n = 7 ∨ n = 9) :
    compProdSum (fun (i : Fin 3) k =>
      if i.val = 2 then fibStep 5 k
      else fibStep (1 + 2 * i.val + 1) k - fibStep (1 + 2 * i.val) k) n =
      if n = 7 then 0 else 1 := by
  let g : Fin 3 → PowerSeries ℚ :=
    ![fibStepGF 2 - fibStepGF 1, fibStepGF 4 - fibStepGF 3, fibStepGF 5]
  have hg (i : Fin 3) (k : ℕ) : coeff k (g i) =
      ((if i.val = 2 then fibStep 5 k
        else fibStep (1 + 2 * i.val + 1) k - fibStep (1 + 2 * i.val) k : ℤ) : ℚ) := by
    fin_cases i <;> norm_num [g, coeff_fibStepGF, map_sub, Int.cast_sub]
  rcases hn with rfl | rfl <;>
    apply Int.cast_injective (α := ℚ) <;> push_cast <;>
    rw [cast_compProdSum_eq_coeff_prod _ g hg, Fin.prod_univ_three] <;>
    norm_num [g, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, map_sub, coeff_fibStepGF_small, List.getD]

-- Client: the odd convolution identity computes the degree-5 sum from three sequences.
example : compProdSum (fun (i : Fin 5) k => fibStep (1 + i.val) k) 5 = 1 :=
  (compProdSum_odd 2 1 9 (by decide) (by decide) (by decide)).trans
    (odd_rhs_at_seven_or_nine 9 (Or.inr rfl))

end MathlibExtTest.Combinatorics.Enumerative.FibStepConvolutionCompProdSumEven
