/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.LookaheadMedianEffortSplit
import Mathlib.Tactic

/-! # Median estimation with a report chosen before or after the honest pair

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, pp. 22–23. Vadhan amplifies estimation by repetitions and a median. The two error intensities and the timing of a third report are imposed here. -/

namespace LookaheadMedianEffortSplitTest
open MathlibExt.Probability.LookaheadMedianEffortSplit

example : loss (1/2) (1/4) (fun _ _ ↦ true) = 3/8 ∧
    loss (1/2) (1/4) (fun i j ↦ decide (i=2 ∨ j=2)) = 5/8 := by
  norm_num [loss, Fin.sum_univ_succ]

end LookaheadMedianEffortSplitTest
