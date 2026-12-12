/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PeriodicStopPhaseInversion
import Mathlib.Tactic

/-! # Recovering phase hazards on a cycle

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, finite directed walks and transitions, pp. 35–36. Vadhan represents a finite walk by transition probabilities. The periodic stop mechanism and inverse design from phase mass and lap survival are derived here. -/

open MathlibExt.Probability.PeriodicStopPhaseInversion
namespace PeriodicStopPhaseInversionTest
-- An alternating pair of hazards 1/2 and 1/4 leaves 3/8 of the mass after a lap.
private noncomputable def h (i : ℕ) : ℝ := if i%2=0 then 1/2 else 1/4
example : live h 2=3/8 ∧ live h 3=3/16 := by norm_num [live,h]
end PeriodicStopPhaseInversionTest
