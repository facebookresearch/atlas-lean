/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ReturnDiagonalGainCalibration
import Mathlib.Tactic

/-! # Endpoint gain calibration from return-only second steps

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, transition matrices, p. 36. Vadhan describes walks through transition matrices. The masked one-step and return-only inverse is derived here. -/

namespace ReturnDiagonalGainCalibrationTest
open MathlibExt.Probability.ReturnDiagonalGainCalibration

example : path (fun i j : Bool ↦ if i=j then (3/4:ℝ) else 1/4) 1 true true=5/8 := by
  norm_num [path,Fintype.sum_bool]

end ReturnDiagonalGainCalibrationTest
