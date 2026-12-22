/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ThresholdDonorOrientationCalibration
import Mathlib.Tactic

/-! # Calibrating a common-threshold donor selector

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.7, two-secret answers, p. 163. Vadhan permits answers from either secret. The common-threshold selector and identification from marginal means and covariance signs are proved here. -/

namespace ThresholdDonorOrientationCalibrationTest
open MathlibExt.InformationTheory.ThresholdDonorOrientationCalibration
example : 0 < cov true true (1/5) (3/4) ∧ cov true false (1/5) (3/4) < 0 := by norm_num [cov]
end ThresholdDonorOrientationCalibrationTest
