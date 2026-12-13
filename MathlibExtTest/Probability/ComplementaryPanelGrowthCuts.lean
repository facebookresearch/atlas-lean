/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ComplementaryPanelGrowthCuts
import Mathlib.Tactic

/-! # Cutoff threshold for identifying an unreported panel-size increase

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, Theorem 2.21, p. 22. Vadhan treats independent repetitions. The calibration threshold for two opposite one-sided unanimity surveys is local. -/

namespace ComplementaryPanelGrowthCutsTest

-- Two cutoff pairs fit increments one and two, with separate common arm gains.
example : let f := fun i : Bool ↦ if i then (3/4:ℝ) else 1/4
    let g := fun i : Bool ↦ if i then (9/10:ℝ) else 1/10
    ∀ i, (8/5)*(f i)^2=g i ∧ (8/5)*(1-f i)^2=1-g i := by
  intro f g i; cases i <;> norm_num [f,g]

end ComplementaryPanelGrowthCutsTest
