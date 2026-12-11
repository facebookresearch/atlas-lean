/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.StoppedExpertRegret
import Mathlib.Tactic

open Filter MathlibExt.GameTheory.StoppedExpertRegret
open scoped Topology

namespace MathlibExtTest.StoppedExpertRegret

-- The stopping coin comes after play: at stopping probability one there is a round, not zero.
example : IsLeast {L : ℝ | ∃ P : List Outcome → ℕ → ℝ, (∀ h m, P h m ∈ Set.Icc (0 : ℝ) 1) ∧
    Tendsto (fun n => capped false 0 P n [] 0) atTop (𝓝 L)} (1 / 2) := by
  have h := (stopping_value 1 (by norm_num) le_rfl).1
  norm_num at h ⊢
  exact h

-- r=1/2 gives continuation probability 4/5 and starting value 5/6. After a gap of two
-- the worse expert receives probability 1/8 and the remaining game value is 5/24.
example : Tendsto (fun n => capped false (4 / 5) (fun _ j => (1 / 2 : ℝ) ^ j / 2) n [] 2)
    atTop (𝓝 (5 / 24)) := by
  have h := (minimax_certificate (1 / 2) (by norm_num) (by norm_num) (fun _ _ => 0)
    (by intro _ _; constructor <;> norm_num) [] 2).2.2.2
  norm_num at h ⊢; exact h

-- One-round worst and fair need not agree for a non-minimax forecaster, even at a tie.
example : capped false (4 / 5) (fun _ _ => 1) 1 [] 0 = 1 ∧
    capped true (4 / 5) (fun _ _ => 1) 1 [] 0 = 1 / 2 := by
  norm_num [capped, gain]

-- A lower expert catching up changes the hindsight comparator, and regret can decrease.
example : gain 0 (1 / 4) = 3 / 4 ∧ gain 1 (1 / 4) = -(1 / 4) ∧ down 0 = 1 ∧ down 1 = 0 := by
  norm_num [gain, down]

end MathlibExtTest.StoppedExpertRegret
