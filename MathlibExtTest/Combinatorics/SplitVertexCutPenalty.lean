/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SplitVertexCutPenalty
import Mathlib.Tactic

/-! # A consistency price for a split cut vertex

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.4, cut scores, pp. 31–32. Vadhan scores a cut by its crossing edges. The two-copy penalty, local improvement and sharp uniform price are derived here. -/

namespace SplitVertexCutPenaltyTest
open MathlibExt.Combinatorics.SplitVertexCutPenalty
example : margin (fun i : Bool ↦ if i then 7 else 2) id= -5 := by norm_num [margin,Fintype.sum_bool]
end SplitVertexCutPenaltyTest
