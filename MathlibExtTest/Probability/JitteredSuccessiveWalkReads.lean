/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.JitteredSuccessiveWalkReads
import Mathlib.Tactic

/-! # Unmarked extra steps in successive endpoint measurements

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, finite transition matrices, pp. 35–37; §4.3, squaring walks, pp. 105–106. Vadhan composes finite walk transitions. The unmarked extra-step model, half threshold and inverse are proved here. -/

namespace JitteredSuccessiveWalkReadsTest
open MathlibExt.Probability.JitteredSuccessiveWalkReads
example (P : Matrix Bool Bool ℝ) (h : P false true=1/2) : clock P (1/3) false true=1/6 := by
  simp [clock,Matrix.add_apply,Matrix.smul_apply,h]; norm_num
end JitteredSuccessiveWalkReadsTest
