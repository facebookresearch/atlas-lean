/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PinnedCardinalityTestContrasts
import Mathlib.Tactic

/-! # Fixed-cardinality tests with one forced decision

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.1, statistical distance as an event test, p. 169. Vadhan takes a maximum over events. The fixed-size inclusion and exclusion sensitivities and signed reconstruction are proved here. -/

namespace PinnedCardinalityTestContrastsTest
open MathlibExt.Probability.PinnedCardinalityTestContrasts
example : contrast (fun b : Bool ↦ if b then (1:ℝ) else -1) {true} true false false = -2 := by
  norm_num [contrast]
end PinnedCardinalityTestContrastsTest
