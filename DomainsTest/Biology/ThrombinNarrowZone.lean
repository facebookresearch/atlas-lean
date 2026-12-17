/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ThrombinNarrowZone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace DomainsTest.Biology.ThrombinNarrowZone

open WantedExt.Biology.ThrombinNarrowZoneWanted

-- With n = 2 the two positive equilibria are 2/5 and 3/5. The upper one
-- gives A = 11, below 2Dσ = 12. The unique matching speed is negative.
example (c : ℝ) :
    (deriv (aheadProfile 1 6 (3 / 5) c) 0) ^ 2 - (deriv (behindProfile (3 / 5)) 0) ^ 2 =
      99 / 50 ↔ c = -1 / Real.sqrt 22 := by
  have largest : ∀ w ∈ Set.Ioo (0 : ℝ) 1, 25 * w ^ (2 - 1 : ℕ) * (1 - w) = 6 →
      w ≤ 3 / 5 := by
    intro w _ e
    norm_num at e
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (show 0 < w - 2 / 5 by linarith)]
  obtain ⟨_, _, _, _, hI, _, _, branch, _, _⟩ :=
    narrow_reaction_zone_speed 2 (by decide) 25 6 1 (3 / 5) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) largest (by norm_num)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, jump, speed⟩ := branch c
  have h := jump.trans speed
  rw [hI] at h
  norm_num at h ⊢
  exact h

-- The two branches agree at the origin, but their derivatives do not.
example {D σ z : ℝ} (c : ℝ) (hD : 0 < D) (hσ : 0 < σ) (hz : 0 < z) :
    aheadProfile D σ z c 0 = behindProfile z 0 ∧
      deriv (aheadProfile D σ z c) 0 < deriv (behindProfile z) 0 := by
  have hs := Real.sq_sqrt (show 0 ≤ c ^ 2 + 4 * D * σ by positivity)
  have h : -c < Real.sqrt (c ^ 2 + 4 * D * σ) := by
    nlinarith [Real.sqrt_nonneg (c ^ 2 + 4 * D * σ), mul_pos hD hσ]
  have hr : decayRate D σ c < 0 := div_neg_of_neg_of_pos (sub_neg.mpr h) (by positivity)
  have e := (((hasDerivAt_id' (0 : ℝ)).const_mul (decayRate D σ c)).exp).const_mul z
  constructor
  · simp [aheadProfile, behindProfile]
  · unfold aheadProfile behindProfile
    rw [e.deriv, (hasDerivAt_const (0 : ℝ) z).deriv]
    simpa using mul_neg_of_pos_of_neg hz hr

end DomainsTest.Biology.ThrombinNarrowZone
