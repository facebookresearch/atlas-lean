/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ReturnPenaltyReversalSweep
import Mathlib.Tactic

/-! # Certifying reversal across return penalties

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.2, Theorem 4.17, p. 93. Vadhan analyzes ordered samples along walks. The two-penalty certification for a memory-dependent walk is local. -/

namespace ReturnPenaltyReversalSweepTest
open MathlibExt.Probability.ReturnPenaltyReversalSweep

example : neutral (fun _ _ : Fin 3 ↦ 1) (fun _ ↦ 3) (1/2) := by
  refine ⟨fun _ _ ↦ 1,by norm_num,?_⟩
  intro i j k; norm_num

end ReturnPenaltyReversalSweepTest
