/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.IntervalTicketSurvivalEnvelope
import Mathlib.Tactic

/-! # Unique interval inventory at the pooled survival optimum

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.4, Definition 3.29, p. 71. Vadhan models sampling by finite seed sets. The pooled survival optimum and its identification of an interval inventory are local. -/

namespace IntervalTicketSurvivalEnvelopeTest
open Finset MathlibExt.Probability.IntervalTicketSurvivalEnvelope

-- Occupancies 2,1,2: one long-lived ticket plus one ticket at each outer date.
example : let w := fun i j : ℕ ↦ if (i,j)∈({(0,3),(0,1),(2,3)} : Finset _) then (1:ℤ) else 0
    survive 3 w 1 1=2 ∧ survive 3 w 2 2=1 ∧ survive 3 w 1 3=1 := by decide

end IntervalTicketSurvivalEnvelopeTest
