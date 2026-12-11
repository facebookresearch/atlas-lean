/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.AuditoryStreamingSlowFast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

open Domains.Biology.Neuroscience.AuditoryStreaming

-- At equality the bare gain fires. It is the residual inhibition that prevents firing.
example : firingGain (1 / 2) (1 / 2) = 1 := ite_eq_left le_rfl

-- The first A tone ends at 1/4, and the second B tone starts at 3.
example : thresholdTone 0 (1 / 4) = 1 / 2 :=
  thresholdTone_on (k := 0) (by norm_num [Set.mem_Icc])

example : thresholdTone 1 3 = 1 / 2 :=
  thresholdTone_on (k := 1) (by norm_num [Set.mem_Icc])

-- Neither the first B tone nor any later B tone has started at the first A onset.
example : thresholdTone 1 0 = 0 := by
  have hoff (k : ℕ) : (0 : ℝ) ∉ Set.Icc (2 * (k : ℝ) + 1) (2 * (k : ℝ) + 1 + 1 / 4) := by
    intro hk
    linarith [hk.1, Nat.cast_nonneg (α := ℝ) k]
  simp only [thresholdTone, hoff, ↓reduceIte, tsum_zero]

-- Even at full tone strength and for arbitrarily small fast time constants, a silent
-- trajectory is compatible with both positive synaptic histories.
example (τ : Set.Ioi (0 : ℝ)) :
    IsStreamingTrajectory (1 / 2) 2 1 (1 / 2) τ ⟨1, one_pos⟩
      (thresholdTone 0) (thresholdTone 1) (fun _ => 0) (fun _ => 0)
      (fun t => Real.exp (-(t + 1 / 2))) (fun t => Real.exp (-(t + 1 / 2))) :=
  silent_trajectory_at_threshold.2.1 τ
