/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.EndpointVisibilityWalkCalibration
import Mathlib.Tactic

/-! # Calibration with invisible endpoints

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, walk transition matrices, p. 36. Vadhan describes directed walk transition matrices. The sign-dependent endpoint losses and joint calibration are derived here. -/

namespace EndpointVisibilityWalkCalibrationTest
open MathlibExt.Probability.EndpointVisibilityWalkCalibration

example : same (1/2) (1/4) (1/3) (1/2) 2 = 1/24 := by norm_num [same]

end EndpointVisibilityWalkCalibrationTest
