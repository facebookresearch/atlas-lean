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
import MathlibExt.Combinatorics.Enumerative.FibStepConvolutionFibStepGFMixedTriple
import MathlibExt.Combinatorics.Enumerative.FibStepConvolutionSumFibStepMulAdd
import MathlibExtTest.Combinatorics.Enumerative.FibStepConvolutionCompProdSumEven

namespace MathlibExtTest.Combinatorics.Enumerative.FibStepConvolutionFibStepGFMixedTriple

open MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted
open MathlibExtTest.Combinatorics.Enumerative.FibStepConvolutionCompProdSumEven

-- Fibonacci and tribonacci factors with a tribonacci third factor.
example : PowerSeries.X ^ 2 * fibStepGF 2 * fibStepGF 3 * fibStepGF 3 =
    fibStepGF 3 * fibStepGF 3 - fibStepGF 3 * fibStepGF 2 :=
  fibStepGF_mixed_triple 2 3 (by decide) (by decide)

-- One-step and Fibonacci factors with a Fibonacci third factor.
example : PowerSeries.X * fibStepGF 1 * fibStepGF 2 * fibStepGF 2 =
    fibStepGF 2 * fibStepGF 2 - fibStepGF 2 * fibStepGF 1 := by
  simpa only [pow_one] using fibStepGF_mixed_triple (m := 1) (p := 2) (by decide) (by decide)

-- Fibonacci and tribonacci factors with a pentanacci third factor, independent of `m` and `m + 1`.
example : PowerSeries.X ^ 2 * fibStepGF 2 * fibStepGF 3 * fibStepGF 5 =
    fibStepGF 5 * fibStepGF 3 - fibStepGF 5 * fibStepGF 2 :=
  fibStepGF_mixed_triple 2 5 (by decide) (by decide)

-- Tribonacci and tetranacci factors with a one-step third factor, below `m`.
example : PowerSeries.X ^ 3 * fibStepGF 3 * fibStepGF 4 * fibStepGF 1 =
    fibStepGF 1 * fibStepGF 4 - fibStepGF 1 * fibStepGF 3 :=
  fibStepGF_mixed_triple 3 1 (by decide) (by decide)

-- With total degree 3, only the composition (1, 1, 1) contributes.
example : compProdSum (fun i k => ![fibStep 1, fibStep 2, fibStep 1] i k) 3 = 1 := by
  apply Int.cast_injective (α := ℚ)
  change (↑(compProdSum (fun i k => ![fibStep 1, fibStep 2, fibStep 1] i k) 3) : ℚ) = 1
  have h : (fun i k => ![fibStep 1, fibStep 2, fibStep 1] i k) =
      (fun (i : Fin 3) k => fibStep (![1, 2, 1] i) k) := by
    funext i k
    fin_cases i <;> rfl
  rw [h, cast_compProdSum_fibStep, Fin.prod_univ_three]
  norm_num [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, coeff_fibStepGF_small, List.getD]

-- At degree 4 the two double convolutions are 4 and 3, respectively.
private lemma double_difference_at_four :
    ∑ j ∈ Finset.range (4 + 1), fibStep 1 j * fibStep 2 (4 - j) -
      ∑ j ∈ Finset.range (4 + 1), fibStep 1 j * fibStep 1 (4 - j) = 1 := by
  apply Int.cast_injective (α := ℚ)
  push_cast
  norm_num [Finset.sum_range_succ, ← coeff_fibStepGF, coeff_fibStepGF_small, List.getD]

-- Client: the general identity yields the same value.
example : compProdSum (fun i k => ![fibStep 1, fibStep 2, fibStep 1] i k) 3 = 1 :=
  (compProdSum_fibStep_triple 1 1 4 (by decide) (by decide) (by decide)).trans
    double_difference_at_four

end MathlibExtTest.Combinatorics.Enumerative.FibStepConvolutionFibStepGFMixedTriple
