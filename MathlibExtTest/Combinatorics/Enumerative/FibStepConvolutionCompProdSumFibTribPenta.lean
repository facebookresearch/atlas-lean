/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.FinCases
import MathlibExt.Combinatorics.Enumerative.FibStepConvolutionCompProdSumFibTribPenta
import MathlibExt.Combinatorics.Enumerative.FibStepConvolutionSumFibStepMulAdd
import MathlibExtTest.Combinatorics.Enumerative.FibStepConvolutionCompProdSumEven

/-! # Tests for the triple convolutions with Fibonacci and tribonacci factors -/

namespace MathlibExtTest.Combinatorics.Enumerative.FibStepConvolutionCompProdSumFibTribPenta

open MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted PowerSeries
open MathlibExtTest.Combinatorics.Enumerative.FibStepConvolutionCompProdSumEven

-- Only the composition (1, 1, 1) contributes at degree 3; none do at degree 2.
example (t : ℕ) (ht : t = 2 ∨ t = 3) :
    2 * compProdSum (fun (i : Fin 3) k => fibStep (![2, 3, 5] i) k) t =
      if t = 2 then 0 else 2 := by
  rcases ht with rfl | rfl <;>
    apply Int.cast_injective (α := ℚ) <;> push_cast <;>
    rw [cast_compProdSum_fibStep, Fin.prod_univ_three] <;>
    norm_num [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, coeff_fibStepGF_small, List.getD]

-- Compute the other side independently of the convolution.
private lemma rhs_at_seven_or_eight (n : ℕ) (hn : n = 7 ∨ n = 8) :
    fibStep 5 n - fibStep 5 (n - 1) + fibStep 5 (n - 2) -
      fibStep 3 n - fibStep 3 (n - 2) + fibStep 2 (n - 1) = if n = 7 then 0 else 2 := by
  have h (m k : ℕ) : coeff k (fibStepGF m) = (fibStep m k : ℚ) := by
    simpa using coeff_X_pow_mul_fibStepGF m 0 k
  rcases hn with rfl | rfl <;>
    apply Int.cast_injective (α := ℚ) <;> push_cast <;>
    norm_num [← h, coeff_fibStepGF_small, List.getD]

-- Client: the theorem gives the independently checked value at n = 8.
example : 2 * compProdSum (fun i k => ![fibStep 2, fibStep 3, fibStep 5] i k) 3 = 2 :=
  (two_mul_compProdSum_fib_trib_penta 8 (by decide)).trans (rhs_at_seven_or_eight 8 (Or.inr rfl))

-- The first nonzero contribution is from (1, 1, 1) at degree 3.
example (n : ℕ) (hn : n = 0 ∨ n = 3) :
    compProdSum (fun i k => ![fibStep 2, fibStep 3, fibStep 4] i k) n =
      if n = 0 then 0 else 1 := by
  have hs : (fun i k => ![fibStep 2, fibStep 3, fibStep 4] i k) =
      (fun (i : Fin 3) k => fibStep (![2, 3, 4] i) k) := by
    funext i k
    fin_cases i <;> rfl
  rw [hs]
  rcases hn with rfl | rfl <;>
    apply Int.cast_injective (α := ℚ) <;> push_cast <;>
    rw [cast_compProdSum_fibStep, Fin.prod_univ_three] <;>
    norm_num [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, coeff_fibStepGF_small, List.getD]

-- The values on the right are 4 + 1 - 7 + 2 and 29 + 8 - 44 + 8.
private lemma tetra_rhs_at_zero_or_three (n : ℕ) (hn : n = 0 ∨ n = 3) :
    fibStep 4 (n + 4) + fibStep 4 (n + 2) - fibStep 3 (n + 5) + fibStep 2 (n + 3) =
      if n = 0 then 0 else 1 := by
  rcases hn with rfl | rfl <;>
    apply Int.cast_injective (α := ℚ) <;> push_cast <;>
    norm_num [← coeff_fibStepGF, coeff_fibStepGF_small, List.getD]

-- Client: the closed form computes the first nonzero triple convolution.
example : compProdSum (fun i k => ![fibStep 2, fibStep 3, fibStep 4] i k) 3 = 1 :=
  (compProdSum_fib_trib_tetra 3).trans (tetra_rhs_at_zero_or_three 3 (Or.inr rfl))

end MathlibExtTest.Combinatorics.Enumerative.FibStepConvolutionCompProdSumFibTribPenta
