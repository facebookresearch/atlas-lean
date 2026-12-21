/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.FrozenOriginClockSandwich
import Mathlib.Tactic

/-! # Frozen origin shutters on walk observations

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, p. 36. Vadhan takes powers of a walk transition matrix. Here the shutter is selected once per observation, including at the two-step horizon. -/

namespace FrozenOriginClockSandwichTest
open MathlibExt.Probability.FrozenOriginClockSandwich

example (z : Bool → ℝ) : second (0 : Matrix Bool Bool ℝ) z = 1 := by simp [second]

end FrozenOriginClockSandwichTest
