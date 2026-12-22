/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.UnknownLeadGapCohortClock
import Mathlib.Tactic

/-! # A hidden lead cutoff in geometric cohorts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, repeated randomized decisions, pp. 22–23. Vadhan analyzes independent repetitions. The three separately normalized lead cohorts and their unknown lag are derived here. -/

namespace UnknownLeadGapCohortClockTest
open MathlibExt.Probability.UnknownLeadGapCohortClock

example : agrees 1 2 (fun _ : Bool ↦ 1) (fun _ ↦ 3) (fun _ ↦ 1) (fun _ ↦ 2) := by
  refine ⟨3,6,2/3,by norm_num,by norm_num,by norm_num,?_⟩; intro i; norm_num

end UnknownLeadGapCohortClockTest
