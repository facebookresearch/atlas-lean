/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.DualUnanimityMomentWindow
import Mathlib.Tactic

/-! # Simultaneous endpoint masses in repetition panels

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.4, pp. 68–70. Vadhan bounds error from second moments of repeated decisions. Here both all-equal outcomes must fit one count law, not two independent worst-case tail bounds. -/

namespace DualUnanimityMomentWindowTest
open MathlibExt.Probability.DualUnanimityMomentWindow

example : fits 2 0 0 2 4 (fun i ↦ if i=1 then 1 else 0) := by
  norm_num [fits, Finset.sum_range_succ]; intros; split <;> norm_num

end DualUnanimityMomentWindowTest
