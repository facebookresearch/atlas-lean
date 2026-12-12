/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.AugmentedMajorityFlipCalibration
import Mathlib.Tactic

/-! # Changing an odd majority with two private voters

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.2, majority repetition, p. 20; §2.3.1, independent votes, pp. 23–24. Vadhan uses independent majority repetition. The controlled private-voter flip and the remaining background-polarity ambiguity are proved here. -/

namespace AugmentedMajorityFlipCalibrationTest
open MathlibExt.Probability.AugmentedMajorityFlipCalibration
example : (readings (1/2) (1/3) (3/4) 1).1=1/8 ∧
    (readings (1/2) (1/3) (3/4) 1).2.1=1/12 := by norm_num [readings]
end AugmentedMajorityFlipCalibrationTest
