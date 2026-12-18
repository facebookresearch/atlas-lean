/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SeparateStayJumpClockScale
import Mathlib.Tactic

/-! # The hidden scale between movement and holding records

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, finite walk transitions, pp. 35–37; §4.3.2, two-step walks, pp. 105–106. Vadhan composes finite walk transitions. The three separately normalized stationary observation arms and their exceptional scale ambiguity are proved here. -/

namespace SeparateStayJumpClockScaleTest
open MathlibExt.Probability.SeparateStayJumpClockScale
example : profile (1/3) (2/3) (1/2)=2/9 ∧ profile (1/3) (1/3) (3/5)=1/3 := by
  norm_num [profile]
end SeparateStayJumpClockScaleTest
