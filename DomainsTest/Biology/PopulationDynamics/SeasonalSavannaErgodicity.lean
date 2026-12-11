/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationDynamics.SeasonalSavannaProcess

/-! # Seasonal savanna boundary and parameter checks -/

@[expose] public section

open SeasonalSavanna Filter Set
open scoped Topology NNReal

-- The grass upper endpoint is admitted; unequal losses act on the correct components.
example : let x : Biomass := (⟨1/2, by constructor <;> norm_num⟩, ⟨1, by constructor <;> norm_num⟩)
    let θ : Loss := (⟨1/4, by constructor <;> norm_num⟩, ⟨3/4, by constructor <;> norm_num⟩)
    ((burn x θ).1.val, (burn x θ).2.val) = (3/8, 1/4) := by norm_num [burn]

-- Both seasons may use these same legal parameters. The woody logarithmic condition is strict,
-- but no choice of positive grass exponent or uniform negative margin works.
example : 0 < (1 : ℝ) + 1 * Real.log (1 - 1 / 2) ∧
    ¬ ∃ a ∈ Ioc (0 : ℝ) 1, ∃ ε > (0 : ℝ), ∀ w ∈ Ioo (0 : ℝ) 1,
      ∀ᶠ g in 𝓝[>] (0 : ℝ), grassDrift 1 1 (1/2) (1/2) a w g ≤ -ε := by
  constructor
  · rw [show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, Real.log_inv, one_mul]
    linarith [Real.log_lt_sub_one_of_pos (by norm_num : 0 < (2 : ℝ)) (by norm_num)]
  · rintro ⟨a, ha, h⟩
    exact no_uniform_grassDrift 1 1 (1/2) (1/2) ha.1 h

-- On a nonconstant sequence, the first entry's time is a dummy, not the first holding time.
example (s₀ s₁ : ℝ≥0) (x : Biomass) :
    jumpTime (fun n => (if n = 0 then s₀ else s₁, x)) 2 = 2 * s₁ := by
  simp [jumpTime, Finset.sum_range_succ, two_mul]

-- At the deterministic boundary the full event law is supported at the opposite season, age zero.
example {m : Model} {b : Bool} (F : SeasonFlow m b) (x : State m b) {t : ℝ≥0}
    (ht : x.2.val.1 + t = m.length x.2.val.2) :
    postJumpLaw F x t {y | y.2.val.1 = 0 ∧ y.2.val.2 = !x.2.val.2} = 1 := by
  rw [postJumpLaw_boundary F x ht]
  exact MeasureTheory.Measure.dirac_apply_of_mem (by simp)
