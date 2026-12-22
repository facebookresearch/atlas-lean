/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BinaryBlockWalkApproximation
import Mathlib.Tactic

/-! # Approximation of walks by binary blocks

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, Definition 2.50 and Lemma 2.51, pp. 36–37. Vadhan describes row evolution and bounds spectral contraction for regular graphs. The minimax binary approximation and defect recurrence here are local. -/

open MathlibExt.Probability.BinaryBlockWalkApproximation Finset
namespace BinaryBlockWalkApproximationTest
-- The first two hidden states share the visible label false, but chance of moving to true
-- is respectively 1/4 and 3/4. The best single prediction on their common block is 1/2.
private def label (i : Fin 3) : Bool := decide (i=2)
private noncomputable def P : Fin 3 → Fin 3 → ℝ := ![![3/4,0,1/4],![0,1/4,3/4],![0,0,1]]
example : chance P label 0 = 1/4 ∧ chance P label 1 = 3/4 := by
  have e : univ.filter (fun i ↦ label i = true) = {2} := by decide +kernel
  norm_num [chance,e,P]
example (a d : ℝ) (lo : |(1/4 : ℝ)-a| ≤ d) (hi : |(3/4 : ℝ)-a| ≤ d) : 1/4 ≤ d := by
  linarith [(abs_le.mp lo).1,(abs_le.mp hi).2]
end BinaryBlockWalkApproximationTest
