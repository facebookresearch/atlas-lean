/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.HiddenBitThreeReadCalibration
import Mathlib.Tactic

/-! # Three-read calibration of a hidden binary walk

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, finite walk transition matrices and powers, pp. 35–37. Vadhan describes transition matrices of finite walks. The binary hidden-observation model and its moment inversion are proved here. -/

open MathlibExt.Probability.HiddenBitThreeReadCalibration
namespace HiddenBitThreeReadCalibrationTest
-- A half-persistent fair hidden bit remains true with probability three quarters.
example : step (1/2) (1/2) true true=3/4 := by norm_num [step]
end HiddenBitThreeReadCalibrationTest
