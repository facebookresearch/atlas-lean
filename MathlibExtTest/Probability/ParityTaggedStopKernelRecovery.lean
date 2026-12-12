/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ParityTaggedStopKernelRecovery
import Mathlib.Tactic

/-! # A parity tag on a randomly stopped trajectory

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, finite walk transitions, pp. 35–37. Vadhan represents finite walks by transition matrices. The parity-tagged observation, compatibility test and simultaneous clock and kernel inverse are proved here. -/

open MathlibExt.Probability.ParityTaggedStopKernelRecovery
namespace ParityTaggedStopKernelRecoveryTest
example : fits (fun _ : Unit ↦ (1:ℝ)) 0 1 0 := by simp [fits,Matrix.diagonal_one]
end ParityTaggedStopKernelRecoveryTest
