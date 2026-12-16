/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.OctalPeriodicity
import Mathlib.Tactic

open MathlibExt.GameTheory.OctalPeriodicity

-- Removing one counter may leave zero, one, or two strips. A split of length five
-- into lengths two and two is legal, but removing two counters is not.
private def rule (r : ℕ) : Fin 8 := if r = 1 then 7 else 0
example : Legal rule 1 5 2 2 ∧ ¬ Legal rule 1 6 2 2 := by decide

-- Six nonzero lengths suffice to certify *all* the later repetitions, including splits.
example (n : ℕ) (h : 1 ≤ n) : stripValue rule 1 (n + 2) = stripValue rule 1 n := by
  have table := value_of_table rule 1 7 (fun j => j % 2) (by decide)
  apply period_of_window rule 1 1 2 (by decide) (by decide) _ n h
  intro i hi he
  rw [table i (by omega), table (i + 2) (by omega)]; omega
