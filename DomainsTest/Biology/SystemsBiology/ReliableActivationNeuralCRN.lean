/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.SystemsBiology.ReliableActivationNeuralCRN
import Mathlib.Tactic.NormNum.RealSqrt

/-! # Boundary and exact equilibrium checks for the unit-smoothed activation -/

@[expose] public section

open ReliableActivation

example : unitSmoothedRelu 0 = 1 := by norm_num [unitSmoothedRelu]

example : HasDerivAt (fun _ : ℝ => (2 : ℝ)) (1 + (3 / 2) * 2 - 2 ^ 2) 0 := by
  rw [show 1 + (3 / 2 : ℝ) * 2 - 2 ^ 2 = 0 by norm_num]
  exact hasDerivAt_const (0 : ℝ) (2 : ℝ)

end
