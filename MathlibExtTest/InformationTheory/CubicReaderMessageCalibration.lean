/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.CubicReaderMessageCalibration
import Mathlib.Tactic

/-! # Polynomial words through an unknown monic cubic

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Construction 5.14, p. 139. Vadhan uses polynomial messages evaluated on field elements. The simultaneous blind cubic calibration is proved here. -/

namespace CubicReaderMessageCalibrationTest
open MathlibExt.InformationTheory.CubicReaderMessageCalibration
example : symbol (Polynomial.X^2 : Polynomial ℚ) 2 3 4 2=112 := by norm_num [symbol]
end CubicReaderMessageCalibrationTest
