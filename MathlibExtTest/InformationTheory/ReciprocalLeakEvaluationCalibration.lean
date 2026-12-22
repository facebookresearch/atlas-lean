/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ReciprocalLeakEvaluationCalibration
import Mathlib.Tactic

/-! # Joint calibration of a reciprocal leak on polynomial symbols

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Construction 5.14 and Proposition 5.15, pp. 139–140. Vadhan encodes a message by field evaluations. The nonlinear response model and its simultaneous coefficient and message recovery are derived here. -/

namespace ReciprocalLeakEvaluationCalibrationTest
open MathlibExt.InformationTheory.ReciprocalLeakEvaluationCalibration
example : readout (Polynomial.X : Polynomial ℚ) 3 2 (-1) 2=6 := by norm_num [readout]
end ReciprocalLeakEvaluationCalibrationTest
