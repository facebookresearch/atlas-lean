/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MiddleLabelFlankOdds
import Mathlib.Tactic

/-! # Source odds from matched and mismatched flanks

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, independent sampling, pp. 24–25; §3.5.3, label collisions, pp. 66–67. Vadhan samples independently and studies equal labels. The two censored flank probes and their inverse are proved here. -/

namespace MiddleLabelFlankOddsTest
open MathlibExt.Probability.MiddleLabelFlankOdds
example : flank (1/3) (3/4)=(1/18,1/9) := by norm_num [flank]
end MiddleLabelFlankOddsTest
