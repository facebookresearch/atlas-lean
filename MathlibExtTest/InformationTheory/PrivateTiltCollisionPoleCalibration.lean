/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PrivateTiltCollisionPoleCalibration
import Mathlib.Tactic

/-! # Private calibration of single-label collision tilts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.2, collision probability, p. 180. Vadhan measures coincidences of independent draws. Here the sample law is tilted at one label and both the tilt strength and reported collision units are unknown for each label. -/

namespace PrivateTiltCollisionPoleCalibrationTest
open MathlibExt.InformationTheory.PrivateTiltCollisionPoleCalibration

example : meter (1/2) (1/2) 2 3 1 1=23/8 := by norm_num [meter]

end PrivateTiltCollisionPoleCalibrationTest
