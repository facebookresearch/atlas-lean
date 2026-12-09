/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DecreasingLargestPrimeFactorChainErdosProblem648

/-!
# Tests for Erdős Problem 648

We derive the order of the square of the extremal function and check that its value at `17`
is at least `3`, using a chain with largest prime factors `7`, `5`, and `2`.
-/

namespace MathlibExtTest.NumberTheory.DecreasingLargestPrimeFactorChainErdosProblem648

open MathlibExt.NumberTheory.DecreasingLargestPrimeFactorChainErdosProblem648Wanted
open Filter

example : Asymptotics.IsTheta atTop (fun n : ℕ => (decreasingPrimeFactorChain n : ℝ) ^ 2)
    (fun n => (n : ℝ) / Real.log n) := by
  apply (Asymptotics.IsTheta.pow decreasingPrimeFactorChainOrder_holds 2).trans_eventuallyEq
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  exact Real.sq_sqrt (div_nonneg (Nat.cast_nonneg n) (Real.log_pos hn').le)

example : 3 ≤ decreasingPrimeFactorChain 17 := by
  unfold decreasingPrimeFactorChain
  refine le_csSup ?_ ?_
  · refine ⟨17, ?_⟩
    rintro t ⟨a, ha, hn, _⟩
    simpa using Fintype.card_le_of_injective
      (fun i : Fin t => (⟨a i, (hn i).2⟩ : Fin 17))
      (fun i j hij => ha.injective (congrArg Fin.val hij))
  · refine ⟨(fun i => match i.val with | 0 => 7 | 1 => 10 | _ => 16), ?_, ?_, ?_⟩
    all_goals decide +kernel

end MathlibExtTest.NumberTheory.DecreasingLargestPrimeFactorChainErdosProblem648
