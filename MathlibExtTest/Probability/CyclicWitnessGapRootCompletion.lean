/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CyclicWitnessGapRootCompletion
import Mathlib.Tactic

/-! # Completing circular priority witness incidences

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.3, first satisfied clause, pp. 29–30. Vadhan credits a satisfying input to a first satisfied clause. This circular next-witness gap observation and root completion are derived here. -/

namespace CyclicWitnessGapRootCompletionTest
open MathlibExt.Probability.CyclicWitnessGapRootCompletion

example : gaps 3 (fun _ _ ↦ 0) (fun i j k ↦ if (i,j,k)=(0,1,3) then 1 else 0) 0 3=(0,1) := by
  norm_num [gaps,Finset.sum_range_succ]

end CyclicWitnessGapRootCompletionTest
