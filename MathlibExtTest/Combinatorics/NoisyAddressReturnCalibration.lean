/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.NoisyAddressReturnCalibration
import Mathlib.Tactic

/-! # Noisy return reports of refreshed addresses

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, static hashing, p. 67. Vadhan considers collisions of directory addresses. The temporal readout, detector and their joint calibration are derived here. -/

namespace NoisyAddressReturnCalibrationTest
open MathlibExt.Combinatorics.NoisyAddressReturnCalibration
example : report (1/2) (1/4) (3/4) (1/3) 1 = 7/12 := by norm_num [report]
end NoisyAddressReturnCalibrationTest
