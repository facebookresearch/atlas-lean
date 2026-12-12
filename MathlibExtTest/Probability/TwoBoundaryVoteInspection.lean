/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.TwoBoundaryVoteInspection
import Mathlib.Tactic

/-! # Inspection order near vote stopping boundaries

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, Proposition 2.22, pp. 22–23. Vadhan analyzes amplification by independent repetitions and a majority decision. The early stopping costs and the swap identity are proved here. -/

open MathlibExt.Probability.TwoBoundaryVoteInspection
namespace TwoBoundaryVoteInspectionTest
-- If either answer decides, only the first reading is charged.
example : readVote (1/4) 3 (readVote (1/2) 7 (fun _ _ ↦ 0)) 1 1=3 := by norm_num [readVote]
end TwoBoundaryVoteInspectionTest
