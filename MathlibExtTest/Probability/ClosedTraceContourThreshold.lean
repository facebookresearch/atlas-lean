/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ClosedTraceContourThreshold
import Mathlib.Tactic

/-! # Complete contour surveys of closed binary trace inventories

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, Definition 2.50 and Lemma 2.51, p. 37. Vadhan treats walks through their transition operators. The threshold for identifying pooled two-state path contrasts is local. -/

namespace ClosedTraceContourThresholdTest
open MathlibExt.Probability.ClosedTraceContourThreshold Polynomial Finset

-- Opposite rows keep the column totals fixed; their common polynomial vanishes at 1 and 2.
example : let f : ℝ[X] := (X-1)*(X-2)
    let P := fun i : ℕ ↦ if i=0 then f else -f
    readout 2 P (1/2) (1/3) ≠ 0 := by norm_num [readout,sum_range_succ]

end ClosedTraceContourThresholdTest
