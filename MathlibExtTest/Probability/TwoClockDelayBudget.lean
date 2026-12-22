/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.TwoClockDelayBudget
import Mathlib.Tactic

/-! # Two phase-uniform delay banks with different optimal-mean deadlines

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.4, Definition 3.29, p. 71. Vadhan formulates finite-seed sampling. The paired modular delay designs, simultaneous uniformity, and average-delay optimality are local. -/

namespace TwoClockDelayBudgetTest
open Finset

-- On clocks 3 and 7 both banks consume 84 ticks in total over 21 seeds.
-- The sum bank never waits past 8, but the long policy reaches 20.
example : (∑ j ∈ range 7, ∑ i ∈ range 3, (i+j)) = 84 ∧
    (∑ j ∈ range 7, ∑ i ∈ range 3, (if j+1=7 then j+7*i else j)) = 84 ∧
    6+7*2 = 20 := by decide

end TwoClockDelayBudgetTest
