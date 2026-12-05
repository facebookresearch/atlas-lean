/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.Instrumentation.NonParalyzableDeadTime
import Mathlib.Tactic.NormNum

open Set WantedExt.Physics

-- The zero input is recorded as zero and is recovered by the inverse.
example (τ : ℝ) (hτ : 0 < τ) :
    let m : ℝ → ℝ := fun n => n / (1 + n * τ)
    m 0 = 0 ∧ (0 : ℝ) = m 0 / (1 - m 0 * τ) :=
  ⟨(nonParalyzable_deadTime hτ).1.2.1, (nonParalyzable_deadTime hτ).2.1.2.1 0 le_rfl⟩

-- With dead time 1/2, recorded rate 1 corrects to true rate 2, and half the events are lost.
example :
    let m : ℝ → ℝ := fun n => n / (1 + n * (1 / 2 : ℝ))
    m 2 = 1 ∧ (2 - m 2) / 2 = 1 / 2 ∧ m 2 * (1 / 2) = 1 / 2 := by
  have h := nonParalyzable_deadTime (τ := 1 / 2) (by norm_num)
  have hr : (1 : ℝ) ∈ Ico 0 (1 / (1 / 2 : ℝ)) := by
    constructor <;> norm_num
  have hcorrected : (1 : ℝ) / (1 - 1 * (1 / 2)) = 2 := by norm_num
  have hright := (h.2.1.2.2 1 hr).2
  dsimp only at hright
  rw [hcorrected] at hright
  obtain ⟨hloss, hdead⟩ := h.2.2 2 (by norm_num)
  have hfraction : (2 : ℝ) * (1 / 2) / (1 + 2 * (1 / 2)) = 1 / 2 := by norm_num
  exact ⟨hright, hloss.trans hfraction, hdead.symm.trans hfraction⟩
