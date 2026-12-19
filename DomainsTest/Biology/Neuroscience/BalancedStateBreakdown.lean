/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.BalancedStateBreakdown

/-!
# Tests for the breakdown of the classical balanced state

The theorem applied to the `2 × 2` connectivity with one excitatory and one inhibitory
population, `W = !![1, -2; 1, -1]` (determinant `1`).
-/

namespace DomainsTest.Biology.Neuroscience.BalancedStateBreakdown

open Matrix WantedExt.Biology.Neuroscience.BalancedStateBreakdownWanted

#print axioms infinite_pos_stimulus_neg_rate

private def W : Matrix (Fin 2) (Fin 2) ℝ := !![1, -2; 1, -1]

example : Set.Infinite
    {X : Fin 2 → ℝ | (∀ a, 0 < X a) ∧ ∃ a, (-(W⁻¹ *ᵥ X)) a < 0} := by
  refine infinite_pos_stimulus_neg_rate 2 W ?_ ?_ ?_ ⟨0, 0, by simp [W]⟩
  · simp [W, det_fin_two]
    norm_num
  · intro b
    fin_cases b
    · left; intro a; fin_cases a <;> simp [W]
    · right; intro a; fin_cases a <;> simp [W]
  · intro b
    exact ⟨0, by fin_cases b <;> simp [W]⟩

end DomainsTest.Biology.Neuroscience.BalancedStateBreakdown
