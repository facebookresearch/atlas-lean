/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MixedLagDestinationMaskSufficiency
import Mathlib.Tactic

/-! # Destination masks under arbitrary mode schedules

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, walk transitions, p. 36. Vadhan describes walks by stochastic transitions. These experiments retain only the final state through an unknown destination mask, with prescribed modes along the walk. -/

namespace MixedLagDestinationMaskSufficiencyTest
open MathlibExt.Probability.MixedLagDestinationMaskSufficiency Matrix

example (A : Bool → Matrix (Fin 2) (Fin 2) ℝ) :
    report A (fun _ ↦ 1) true [false] = A true * A false := by simp [report]

end MixedLagDestinationMaskSufficiencyTest
