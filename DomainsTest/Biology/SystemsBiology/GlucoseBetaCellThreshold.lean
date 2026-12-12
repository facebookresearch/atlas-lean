/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.GlucoseBetaCellThreshold
import Mathlib.Tactic.NormNum

/-!
# Tests for the glucose threshold and the domain of the storage rates

The parameter probes below use the explicit formula for `u₂` in the appendix “Transition
functions” of Gallenberger et al. (2012), doi:10.1186/1742-4682-9-46. They distinguish the sign
of a transition *coefficient* from positivity of all independent parameters.
-/

namespace GlucoseBetaCell

example : IsCycleEquilibrium 1 4 2 3 1 2 8 6 12 := by
  norm_num [IsCycleEquilibrium]

example (b s m : ℝ) (he : IsCycleEquilibrium 1 4 2 3 1 1 b s m) :
    b = 0 ∧ s = 0 ∧ m = 0 := by
  have h := (isCycleEquilibrium_iff (p₁ := 1) (p₂ := 4) (p₃ := 2) (p₅ := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 3 1 b s m).mp he
  norm_num [threshold] at h
  exact h

example : ((2 : ℝ) - (1 + 1 * 1) * 1 = 0 ∧ (1 / 4 : ℝ) / 1 * 4 - 1 * 1 = 0) := by
  apply (blood_balance_iff (g := 1) (p₈ := 1) (p₉ := 1 / 4) (bv := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 2 1 1 1 4).2
  norm_num

-- An actual positive solution to the three stationary storage equations: total provision
-- balances secretion, and the second balance determines the reserve pool from the first.
example : (-(1 + 3 : ℝ) * 2 + 2 * 3 + 1 * 2 * 1 = 0 ∧
    (1 : ℝ) * 2 - 2 * 3 + 2 * 2 * 1 = 0 ∧ (4 : ℝ) * (1 - 1) = 0) := by
  apply (storage_balance_iff (u₂ := 2) (p₁₁ := 4) (by norm_num) (by norm_num)
    1 1 2 3 2 2 3 1 1).2
  norm_num

-- Specialize C = h = k = 1 in the appendix; this formula is used only at positive glucose.
private noncomputable def rateDen (f p₉ p₀ g : ℝ) : ℝ :=
  (f * g * (1 + 1 / g) - p₉ * (p₀ + g)) * (1 + g)

-- At threshold g = 1, all independent parameters are positive and p₇ g < p₆,
-- yet the defining equation for u₂ has zero left coefficient and nonzero right side.
example : ¬ ∃ g b s m u₂ : ℝ,
    b ≠ 0 ∧ IsCycleEquilibrium 1 1 1 2 1 g b s m ∧
      rateDen (1 / 2) (1 / 4) 3 g * u₂ = -(1 / 4) * (1 / 2) * g := by
  rintro ⟨g, b, s, m, u₂, hb, he, hu⟩
  rcases (isCycleEquilibrium_iff (p₁ := 1) (p₂ := 1) (p₃ := 1) (p₅ := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 2 g b s m).mp he with h | h
  · exact hb h.1
  · rw [h.1] at hu
    norm_num [threshold, rateDen] at hu

-- For p₀ = 1 the same positive constants instead give a regular rate at g = 1.
-- At x₁ = 0, x₂ = 1/2, b = 1, p = 1/8, the releasable-pool velocity points outward.
-- Here p₁₂ = 1 and u₃ = f p₁₂ g / (1 + g); the combined pool is below p₁₂ b.
example :
    let g : ℝ := 1
    let f : ℝ := 1 / 2
    let p₉ : ℝ := 1 / 4
    let d := rateDen f p₉ 1 g
    let u₂ := -(p₉ * f * g) / d
    let u₃ := f * 1 * g / (1 + g)
    d ≠ 0 ∧ (2 - (1 + 1 * 1) * g = 0) ∧ (1 / 2 : ℝ) < 1 ∧
      u₂ * (1 / 2) + u₃ * 1 * (1 / 8) = -(1 / 32) := by
  norm_num [rateDen]

end GlucoseBetaCell
