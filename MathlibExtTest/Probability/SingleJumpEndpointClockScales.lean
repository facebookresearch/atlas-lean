/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SingleJumpEndpointClockScales
import Mathlib.Tactic

/-! # Holding clocks from paths with exactly one change

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, finite random walks, pp. 35–37. Vadhan propagates finite walks through transition matrices. The one-change censor and the resulting clock ambiguity are proved here. -/

namespace SingleJumpEndpointClockScalesTest
open MathlibExt.Probability.SingleJumpEndpointClockScales
example : observed (fun (_ _ : Bool) ↦ (1:ℝ)) (fun i ↦ if i then 3/4 else 1/4) false true =
    2/3 := by norm_num [observed,Fintype.sum_bool]
end SingleJumpEndpointClockScalesTest
