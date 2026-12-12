/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ShuffledExceptionalDrawCalibration
import Mathlib.Tactic

/-! # Calibration of an anonymous exceptional sample

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, independent finite sampling, p. 24; §3.5.4, moments of sample counts, pp. 68–69. Vadhan considers independent samples and their moments. The exceptional-draw model and recovery from three count statistics are proved here. -/

open MathlibExt.Probability.ShuffledExceptionalDrawCalibration
namespace ShuffledExceptionalDrawCalibrationTest
-- One certain success among two certain failures gives a count of one.
example : readout 2 1 0=(1,0,0) := by norm_num [readout]
end ShuffledExceptionalDrawCalibrationTest
