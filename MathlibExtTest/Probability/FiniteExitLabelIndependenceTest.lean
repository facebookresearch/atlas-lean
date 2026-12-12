/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.FiniteExitLabelIndependenceTest
import Mathlib.Tactic

/-! # Finite verification of time-independent exit labels

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, finite directed walks and transition matrices, pp. 35–37. Vadhan represents walks by transition matrices. The labeled stopping experiment and its finite verification bound are proved here. -/

open MathlibExt.Probability.FiniteExitLabelIndependenceTest
namespace FiniteExitLabelIndependenceTestTest
-- The one-state propagation scales the single possible exit observation.
example : report (fun _ : Unit ↦ 1) (fun _ _ : Unit ↦ 1) (1 : Matrix Unit Unit ℝ) ()=1 := by
  simp [report]
end FiniteExitLabelIndependenceTestTest
