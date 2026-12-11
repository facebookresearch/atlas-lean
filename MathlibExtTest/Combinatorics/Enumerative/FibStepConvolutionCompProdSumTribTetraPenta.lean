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
import MathlibExt.Combinatorics.Enumerative.FibStepConvolutionCompProdSumTribTetraPenta
import MathlibExt.Combinatorics.Enumerative.FibStepConvolutionSumFibStepMulAdd
import MathlibExtTest.Combinatorics.Enumerative.FibStepConvolutionCompProdSumEven

/-! # Tests for triple convolutions with tribonacci and tetranacci factors -/

namespace MathlibExtTest.Combinatorics.Enumerative.FibStepConvolutionCompProdSumTribTetraPenta

open MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted PowerSeries
open MathlibExtTest.Combinatorics.Enumerative.FibStepConvolutionCompProdSumEven

-- Only the composition (1, 1, 1) contributes at degree 3; none do at degree 2.
example (t : ℕ) (ht : t = 2 ∨ t = 3) :
    2 * compProdSum (fun (i : Fin 3) k => fibStep (![3, 4, 5] i) k) t =
      if t = 2 then 0 else 2 := by
  rcases ht with rfl | rfl <;>
    apply Int.cast_injective (α := ℚ) <;> push_cast <;>
    rw [cast_compProdSum_fibStep, Fin.prod_univ_three] <;>
    norm_num [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, coeff_fibStepGF_small, List.getD]

-- Compute the other side independently of the convolution.
private lemma rhs_at_nine_or_ten (n : ℕ) (hn : n = 9 ∨ n = 10) :
    fibStep 5 n + fibStep 5 (n - 2) + fibStep 5 (n - 4) +
      fibStep 3 n - fibStep 3 (n - 2) - 2 * fibStep 4 n = if n = 9 then 0 else 2 := by
  have h (m k : ℕ) : coeff k (fibStepGF m) = (fibStep m k : ℚ) := by
    simpa using coeff_X_pow_mul_fibStepGF m 0 k
  rcases hn with rfl | rfl <;>
    apply Int.cast_injective (α := ℚ) <;> push_cast <;>
    norm_num [← h, coeff_fibStepGF_small, List.getD]

-- Client: the theorem gives the independently checked value at n = 10.
example : 2 * compProdSum (fun i k => ![fibStep 3, fibStep 4, fibStep 5] i k) 3 = 2 :=
  (two_mul_compProdSum_trib_tetra_penta 10 (by decide)).trans (rhs_at_nine_or_ten 10 (Or.inr rfl))

-- At `n = 5` the triple sum has just one contributing composition, (1, 1, 1).
private lemma tetra_triple_at_three :
    compProdSum (fun i k => ![fibStep 2, fibStep 3, fibStep 4] i k) 3 = 1 := by
  have hs : (fun i k => ![fibStep 2, fibStep 3, fibStep 4] i k) =
      (fun (i : Fin 3) k => fibStep (![2, 3, 4] i) k) := by
    funext i k
    fin_cases i <;> rfl
  rw [hs]
  apply Int.cast_injective (α := ℚ)
  push_cast
  rw [cast_compProdSum_fibStep, Fin.prod_univ_three]
  norm_num [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, coeff_fibStepGF_small, List.getD]

-- The first double sum contributes only at j = 4, the second only at j = 5.
example : (∑ j ∈ Finset.range 6, (fibStep 3 j - fibStep 2 j) * fibStep 4 (5 - j)) = 1 ∧
    (∑ j ∈ Finset.range 7, fibStep 2 (6 - j) * (fibStep 4 j - fibStep 3 j)) = 1 := by
  constructor <;> apply Int.cast_injective (α := ℚ) <;> push_cast <;>
    norm_num [Finset.sum_range_succ, ← coeff_fibStepGF, coeff_fibStepGF_small, List.getD]

-- Client: both convolution forms give the value computed above.
example : (∑ j ∈ Finset.range 6, (fibStep 3 j - fibStep 2 j) * fibStep 4 (5 - j)) = 1 ∧
    (∑ j ∈ Finset.range 7, fibStep 2 (6 - j) * (fibStep 4 j - fibStep 3 j)) = 1 := by
  obtain ⟨h₁, h₂⟩ := compProdSum_fib_trib_tetra_eq 5 (by decide)
  exact ⟨h₁.symm.trans tetra_triple_at_three, h₂.symm.trans tetra_triple_at_three⟩

end MathlibExtTest.Combinatorics.Enumerative.FibStepConvolutionCompProdSumTribTetraPenta
