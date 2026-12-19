/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.DiagonalWalkerRowAlignment
import Mathlib.Tactic

/-! # Aligning anonymous transition rows

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, walk transition matrices, p. 36. Vadhan describes directed transition probabilities. The delayed coincidence experiment and its global exchange criterion are derived here. -/

namespace DiagonalWalkerRowAlignmentTest
open MathlibExt.Probability.DiagonalWalkerRowAlignment

example : (reports (1/2) (1/4) (3/4) (1/2)).2.2.2.2 = 33/128 := by
  norm_num [reports]

end DiagonalWalkerRowAlignmentTest
