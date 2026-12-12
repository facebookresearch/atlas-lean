/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PairTiedSketchOffsetInverse
import Mathlib.Tactic

/-! # Uncalibrated squared counters with one tied pair

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.6, frequency-moment sign counters, pp. 75–76; §3.5.4, variance, pp. 68–69. Vadhan sketches the second frequency moment with sign counters. The pair-tying intervention and inverse with a common additive offset are proved here. -/

namespace PairTiedSketchOffsetInverseTest
open MathlibExt.Probability.PairTiedSketchOffsetInverse
example : tied (fun i : Bool ↦ if i then 2 else 1) (1/4) false true = 37/4 := by
  norm_num [tied,Fintype.sum_bool]
end PairTiedSketchOffsetInverseTest
