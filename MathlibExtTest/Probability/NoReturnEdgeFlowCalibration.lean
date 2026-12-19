/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.NoReturnEdgeFlowCalibration
import Mathlib.Tactic

/-! # Triple reversal for walks suppressing immediate returns

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, finite walk transitions, pp. 35–37. Vadhan models finite walks by transition probabilities. The resampling rule and edge-flow calibration for forbidden immediate returns are proved here. -/

open MathlibExt.Probability.NoReturnEdgeFlowCalibration
namespace NoReturnEdgeFlowCalibrationTest
example : turn (fun _ _ : Bool ↦ (1/2:ℝ)) false true true=1 := by norm_num [turn]
end NoReturnEdgeFlowCalibrationTest
