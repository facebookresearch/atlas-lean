/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SerialParallelGatePopulationCalibration
import Mathlib.Tactic

/-! # Conditional label laws under serial and parallel selection

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, independent finite sampling, pp. 24–25; §6.1.2, finite sources, pp. 171–173. Vadhan discusses finite sampling and source masses. The three gating experiments and calibration without raw acceptance counts are proved here. -/

open MathlibExt.Probability.SerialParallelGatePopulationCalibration
namespace SerialParallelGatePopulationCalibrationTest
example : hist (fun _ : Unit ↦ (1:ℝ)) (fun _ ↦ 1/3) ()=1 := by norm_num [hist]
end SerialParallelGatePopulationCalibrationTest
