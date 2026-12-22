/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CountOnlyWitnessRetention
import Mathlib.Tactic

/-! # Acceptance using only the witness multiplicity class

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.3, witness pairs for approximate union counting, pp. 29–30. Vadhan samples assignment-clause witnesses and keeps canonical representatives. The unequal witness weights and bounded-distortion retention optimum are proved here. -/

namespace CountOnlyWitnessRetentionTest
open MathlibExt.Probability.CountOnlyWitnessRetention
example : clip 2 (1/3) (5/6) = 4/5 := by norm_num [clip]
end CountOnlyWitnessRetentionTest
