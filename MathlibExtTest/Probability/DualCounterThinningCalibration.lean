/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.DualCounterThinningCalibration
import Mathlib.Tactic

/-! # Blind calibration of two counters of a common random total

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, independent trials, pp. 22–23; §3.5.4, sample second moments, pp. 68–69. Vadhan considers repeated independent trials and sample second moments. The two-counter experiment and moment-based joint calibration are proved here. -/

open MathlibExt.Probability.DualCounterThinningCalibration
namespace DualCounterThinningCalibrationTest
-- A deterministic single ticket thins to a Bernoulli generating polynomial.
example (a : ℝ) : thin Polynomial.X a=Polynomial.C (1-a)+Polynomial.C a*Polynomial.X := by
  simp [thin]
end DualCounterThinningCalibrationTest
