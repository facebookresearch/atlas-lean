/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.HitTableKillingDeficitCalibration
import Mathlib.Tactic

/-! # First hits and one-step killing deficits

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, finite walks, self-loops and hitting, pp. 35–37. Vadhan discusses finite walks and hitting. The rowwise calibration and zero-deficit ambiguity are proved here. -/

open MathlibExt.Probability.HitTableKillingDeficitCalibration
namespace HitTableKillingDeficitCalibrationTest
example : fits (0 : Matrix Unit Unit ℝ) 1 (fun _ ↦ 1) := by simp [fits,Matrix.diagonal_one]
end HitTableKillingDeficitCalibrationTest
