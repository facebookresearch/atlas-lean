/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.QuenchedSkipModeCalibration
import Mathlib.Tactic

/-! # Positive mode readouts across a shared random skip

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.3, Theorem 2.54, p. 39. Vadhan diagonalizes symmetric walk matrices. The inverse for a shared skip gate from quenched mean and dispersion is derived here. -/

namespace QuenchedSkipModeCalibrationTest
open MathlibExt.Probability.QuenchedSkipModeCalibration

example : readout (1/2) (1/2)=(3/8,1/64) := by norm_num [readout]

end QuenchedSkipModeCalibrationTest
