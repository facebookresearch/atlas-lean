/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Renewal.CensoredCycle
import Mathlib.Tactic.NormNum

open ProbabilityTheory.StoppedCycle

-- Changing the number of completed cycles does not replicate the terminal mark.
example (n : ℕ) : markedTotal (fun i (_ : Unit) ↦ if i = 0 then (7 : ℝ) else -2) (n, ()) =
    (n : ℝ) * (-2) + 7 := by
  simp [markedTotal, Finset.sum_range_succ']
