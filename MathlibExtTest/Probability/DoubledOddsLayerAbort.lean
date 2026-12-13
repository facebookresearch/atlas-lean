/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.DoubledOddsLayerAbort
import Mathlib.Tactic

/-! # Minimax conditional abort cost for exact odds doubling

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, Theorem 2.21, p. 22. Vadhan studies independently repeated trials. The layer-wise minimax cost for exact odds conversion is local. -/

namespace DoubledOddsLayerAbortTest
open MathlibExt.Probability.DoubledOddsLayerAbort

example : fits 2 (1/5) ∧ ¬fits 2 (1/6) := by
  rw [minimax 2 (by decide),minimax 2 (by decide)]; norm_num

end DoubledOddsLayerAbortTest
