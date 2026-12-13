/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.OpposedScanRankDriftFiber
import Mathlib.Tactic

/-! # Opposite first-hit comparisons under rank-dependent drift

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.3, first satisfied clause, p. 30. Vadhan uses the earliest satisfied clause as a canonical witness. These independent skips and the two-order logarithmic drift audit are derived here. -/

namespace OpposedScanRankDriftFiberTest
open MathlibExt.Combinatorics.OpposedScanRankDriftFiber

example : delta (fun i : ℕ ↦ if i%2=0 then (1:ℝ) else -1) 3 id 1=3 := by
  norm_num [delta,Finset.sum_range_succ]

end OpposedScanRankDriftFiberTest
