/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CorruptionStableOrderIntervals
import Mathlib.Tactic

/-! # Order intervals under adversarial replacements

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, Theorem 2.21, p. 22; §3.6, Problem 3.6(4), p. 76. Vadhan treats independent concentration and asks how to amplify a frequency estimator. The exact robust order-interval event and its finite-sample calculation are derived here. -/

open MathlibExt.Probability.CorruptionStableOrderIntervals Finset
namespace CorruptionStableOrderIntervalsTest
-- For (-1,0,0,0,1), four observations are on either weak side of zero. One change can
-- never move the median off zero; two changes can. Strict counts would miss the certificate.
private def x : Fin 5 → ℝ := ![-1,0,0,0,1]
private lemma counts : #{i | x i ≤ 0} = 4 ∧ #{i | (0:ℝ) ≤ x i} = 4 := by
  have a : univ.filter (fun i ↦ x i ≤ 0) = {0,1,2,3} := by
    ext i; simp only [mem_filter,mem_univ,true_and]; fin_cases i <;> norm_num [x]
  have b : univ.filter (fun i ↦ 0 ≤ x i) = {1,2,3,4} := by
    ext i; simp only [mem_filter,mem_univ,true_and]; fin_cases i <;> norm_num [x]
  rw [a,b]; decide +kernel
example : ∀ y : Fin 5 → ℝ, #{i | x i ≠ y i} ≤ 1 → Covers y 0 3 3 := by
  rw [robust,counts.1,counts.2]; decide +kernel
example : ¬∀ y : Fin 5 → ℝ, #{i | x i ≠ y i} ≤ 2 → Covers y 0 3 3 := by
  rw [robust,counts.1,counts.2]; decide +kernel
end CorruptionStableOrderIntervalsTest
