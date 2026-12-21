/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.OddPathErasedProbeSpacing
import Mathlib.Tactic

/-! # Worst one-probe loss on a path with protected ends

The interval placement problem, with the squared-gap cost after one deletion, and its solution
are defined and proved here. -/

namespace OddPathErasedProbeSpacingTest
open MathlibExt.Probability.OddPathErasedProbeSpacing

example : loss 3 (fun _ ↦ 9) (fun _ ↦ 8) 1 false = 660 := by
  norm_num [loss,Finset.sum_range_succ]

end OddPathErasedProbeSpacingTest
