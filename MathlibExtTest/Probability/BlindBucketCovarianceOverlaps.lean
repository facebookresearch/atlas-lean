/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BlindBucketCovarianceOverlaps
import Mathlib.Tactic

/-! # Overlap census without bucket occupancies

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, p. 67. Vadhan describes addresses that receive keys under hashing. Our random subset of resident keys can light several banks, and the individual occupied fractions are not reported. -/

namespace BlindBucketCovarianceOverlapsTest
open MathlibExt.Probability.BlindBucketCovarianceOverlaps

example : lamp (1/2) 2 1 2 1 = 1/2 ∧ lamp (1/2) 2 1 2 2 = 3/8 := by norm_num [lamp]

end BlindBucketCovarianceOverlapsTest
