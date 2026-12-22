/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.AnonymousUnanimityBatchCalibration
import Mathlib.Tactic

/-! # Unknown batch length from positive and negative unanimity

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, independent decision repetitions, pp. 22–23. Vadhan discusses repeated independent decisions. Identification from unanimity and the interval-valued calibration criterion are proved here. -/

open MathlibExt.Probability.AnonymousUnanimityBatchCalibration
namespace AnonymousUnanimityBatchCalibrationTest
-- With two repetitions, the root recovers a fair bias from a quarter unanimity mass.
example : (root 2 (1/4))^2=1/4 := by
  exact Real.rpow_inv_natCast_pow (by norm_num) (by decide)
end AnonymousUnanimityBatchCalibrationTest
