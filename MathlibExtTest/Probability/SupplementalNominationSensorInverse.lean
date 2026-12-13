/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SupplementalNominationSensorInverse
import Mathlib.Tactic

/-! # Supplemental nominations in a bank of noisy hit tests

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, address membership tests, p. 67. Vadhan uses address checks in hashing. The hidden nomination laws and two noisy occupancy cohorts form a separate inverse problem. -/

namespace SupplementalNominationSensorInverseTest
open MathlibExt.Probability.SupplementalNominationSensorInverse

example : readings (fun _ : Bool ↦ 1/2) (fun _ ↦ 1/4) (fun _ ↦ 1) (fun _ ↦ 0) true false
    = ((1/2,1/4,5/8,9/64) : ℝ × ℝ × ℝ × ℝ) := by norm_num [readings]

end SupplementalNominationSensorInverseTest
