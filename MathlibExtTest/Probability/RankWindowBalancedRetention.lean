/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.RankWindowBalancedRetention
import Mathlib.Tactic

/-! # Common rank windows under equal retention

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.1, Definition 6.2, p. 169. Vadhan defines variation by the largest event discrepancy. The equal-retention score tables and their simultaneous window representation are defined and proved here. -/

namespace RankWindowBalancedRetentionTest
open MathlibExt.Probability.RankWindowBalancedRetention

example : mask 2 1 (1 / 4) 1 = 3 / 4 ∧ mask 2 1 (1 / 4) 2 = 1 ∧
    mask 2 1 (1 / 4) 3 = 1 / 4 := by
  norm_num [mask, Finset.mem_Ico]

end RankWindowBalancedRetentionTest
