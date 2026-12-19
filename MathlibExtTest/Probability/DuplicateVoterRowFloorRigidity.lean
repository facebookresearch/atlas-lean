/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.DuplicateVoterRowFloorRigidity
import Mathlib.Tactic

/-! # Majority calibration on repeated-voter rows

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, majority repetition, pp. 22–23. Vadhan motivates majority voting for two-sided error reduction. The duplicate-row design and uncalibrated per-row floors are derived here. -/

namespace DuplicateVoterRowFloorRigidityTest
open MathlibExt.Probability.DuplicateVoterRowFloorRigidity

example : meter (1/3) (3/4) 9 2=6 := by norm_num [meter]

end DuplicateVoterRowFloorRigidityTest
