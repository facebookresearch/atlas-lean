/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.IntegerHorizonSpeedIslands
import Mathlib.Tactic

/-! # Disconnected speed fits for integer horizons

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, p. 36. Vadhan iterates a walk over a sequence of steps. The scalar survival model here hides the integer number of steps from both clocks. -/

namespace IntegerHorizonSpeedIslandsTest
open MathlibExt.Probability.IntegerHorizonSpeedIslands

example : fits 2 1 1 0 := by
  refine ⟨[(0,1)],?_,?_,?_,?_⟩ <;> norm_num [List.mem_singleton]

end IntegerHorizonSpeedIslandsTest
