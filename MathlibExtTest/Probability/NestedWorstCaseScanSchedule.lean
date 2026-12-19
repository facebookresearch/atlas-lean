/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.NestedWorstCaseScanSchedule
import Mathlib.Tactic

/-! # Robust first-success costs from marginal seed counts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.2–2.2.3, one-sided success and repetition, pp. 19–23. Vadhan discusses one-sided randomized tests and repetition. The dependent seed-table adversary and the optimal record-prefix scheduling reduction are proved here. -/

open MathlibExt.Probability.NestedWorstCaseScanSchedule
namespace NestedWorstCaseScanScheduleTest
-- The second of two equally successful tests charges only the remaining two seeds.
example : charge 5 (fun _ : Bool ↦ 3) (fun _ ↦ 1) 0 [true,false] = 7 := by decide
end NestedWorstCaseScanScheduleTest
