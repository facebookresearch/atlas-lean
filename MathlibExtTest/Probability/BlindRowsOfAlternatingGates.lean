/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BlindRowsOfAlternatingGates
import Mathlib.Tactic

/-! # Blind rows in a bank of pairwise alternating updates

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, stochastic walk transitions, p. 36. Vadhan uses a stochastic transition operator for walk steps. This identifiability classification concerns a bank tested through period-two equilibria only. -/

namespace BlindRowsOfAlternatingGatesTest
open MathlibExt.Probability.BlindRowsOfAlternatingGates

example : fits (fun i : Bool ↦ if i then 1/4 else 1/3)
    (fun i ↦ if i then 1/2 else 1/3) (fun _ _ ↦ 1/2) := by
  intro i j _; cases i <;> norm_num

end BlindRowsOfAlternatingGatesTest
