/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.OddPanelReadoutCalibration
import Mathlib.Tactic

/-! # A common noisy majority readout at three odd panel sizes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, repetition and majority amplification, pp. 22–23. Vadhan amplifies decisions by independent repetition. This inverse problem allows unknown readout errors and proves finite calibration. -/

namespace OddPanelReadoutCalibrationTest
open MathlibExt.Probability.OddPanelReadoutCalibration
example : (panel (1/4) 0 1).2.1 = 5/32 := by norm_num [panel]
end OddPanelReadoutCalibrationTest
