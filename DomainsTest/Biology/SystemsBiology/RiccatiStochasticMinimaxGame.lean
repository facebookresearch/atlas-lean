/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.RiccatiStochasticMinimaxGame
import Mathlib.Tactic.NormNum

open EvolutionaryGame

-- Zero initial energy and zero disturbance use the documented total-division convention.
example (q p : ℝ) : scalarFeedbackGain q p (fun _ => 0) (fun _ => 0) = 0 := by
  simp [scalarFeedbackGain]

-- State energy alone is charged when feedback and disturbance both vanish.
example : scalarFeedbackGain 3 0 (fun _ => 2) (fun _ => 0) = 3 := by
  norm_num [scalarFeedbackGain, intervalIntegral.integral_const]
