/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.OddSurplusWalkOccupation
import Mathlib.Tactic

/-! # Maximal occupation spread with an odd traversal surplus

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.2, Theorem 4.17, p. 93. Vadhan studies observations on a walk through a graph. The fixed-range tour and its integer occupation optimum are local. -/

namespace OddSurplusWalkOccupationTest
open MathlibExt.Probability.OddSurplusWalkOccupation

example : spread 2 1 (fun _ ↦ 0) = 60 ∧ spread 2 1 (fun _ ↦ 1) = 48 := by
  norm_num [spread, Finset.sum_range_succ]

end OddSurplusWalkOccupationTest
