/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SaturatedBucketStreamSummary
import Mathlib.Tactic

/-! # Composing saturated bucket updates

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, finite hash tables, pp. 66–67; §3.6, Problem 3.6, pp. 75–76. Vadhan uses finite hash addresses and asks about signed stream counters. The bounded saturating update and its exactly composable history summary are derived here. -/

open MathlibExt.Combinatorics.SaturatedBucketStreamSummary
namespace SaturatedBucketStreamSummaryTest
-- At capacity five, a burst of five additions followed by three removals forgets the
-- initial counter and ends at two. Adding the net update alone would not have this effect.
example : run 5 [5,-3] 0=2 ∧ run 5 [5,-3] 4=2 ∧ run 5 [-3,5] 4=5 := by decide +kernel
end SaturatedBucketStreamSummaryTest
