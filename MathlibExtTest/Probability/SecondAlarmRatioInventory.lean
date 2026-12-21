/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SecondAlarmRatioInventory
import Mathlib.Tactic

/-! # Total-rate ambiguity of anonymous first and second alarms

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Foundations and Trends in Theoretical Computer Science 7 (2012), §2.2.3, Theorem 2.21, p. 22. Vadhan
discusses independent bounded observations. This exponential race and its inverse from a relative
measurement are studied here. -/

namespace SecondAlarmRatioInventoryTest
open MathlibExt.Probability.SecondAlarmRatioInventory Finset

-- Eleven clocks, or just three: heterogeneity makes the fiber finite, not a singleton.
example (z : ℝ) : ratio 15 {12,14} (fun q ↦ if q=12 then 2 else 9) z =
    ratio 20 {12,14} (fun q ↦ if q=12 then 1 else 2) z := by
  norm_num [ratio,Finset.sum_insert]

end SecondAlarmRatioInventoryTest
