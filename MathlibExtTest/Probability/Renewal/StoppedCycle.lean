/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Renewal.StoppedCycle
import Mathlib.Tactic.NormNum

open ProbabilityTheory.StoppedCycle

-- A run with two completed returns includes a third, terminal cycle.
example : total (fun _ : Unit ↦ 2 + 1) (fun i _ ↦ (i : ℝ) - 2) () = -3 := by
  norm_num [total, Finset.sum_range_succ]

-- Immediate complete detachment still contributes its (possibly negative) displacement.
example (x : ℝ) : total (fun _ : Unit ↦ 1) (fun _ _ ↦ x) () = x := by
  simp [total]
