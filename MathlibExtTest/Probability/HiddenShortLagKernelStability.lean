/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.HiddenShortLagKernelStability
import Mathlib.Tactic

/-! # A hidden one-or-two-step observation clock

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, transition matrices and walk powers, pp. 35–37. Vadhan uses transition matrices and their powers for finite walks. The mixed clock, quantitative inverse and two-state aliases are proved here. -/

open MathlibExt.Probability.HiddenShortLagKernelStability
namespace HiddenShortLagKernelStabilityTest
-- At one-step probability one, the observed table is the original one.
example (P : Matrix Bool Bool ℝ) : readout 1 P = P := by ext i j; simp [readout]
end HiddenShortLagKernelStabilityTest
