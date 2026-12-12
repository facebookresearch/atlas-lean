/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.StickyClauseWitnessCensus
import Mathlib.Tactic

/-! # Sticky readouts of hidden double witnesses

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.3, first satisfied clause, p. 30. Vadhan distinguishes a first satisfied clause. Randomizing and reusing the scan order and inverting the resulting witness census are derived here. -/

namespace StickyClauseWitnessCensusTest
open MathlibExt.Probability.StickyClauseWitnessCensus
example : discord (1/2) 1 2 / discord (1/2) 1 1 = 3/2 := by norm_num [discord]
end StickyClauseWitnessCensusTest
