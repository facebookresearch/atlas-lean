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
  simp [jumpTime, two_mul]

-- At the deterministic boundary the full event law is supported at the opposite season, age zero.
example {m : Model} {b : Bool} (F : SeasonFlow m b) (x : State m b) {t : ℝ≥0}
    (ht : x.2.val.1 + t = m.length x.2.val.2) :
    postJumpLaw F x t {y | y.2.val.1 = 0 ∧ y.2.val.2 = !x.2.val.2} = 1 := by
  rw [postJumpLaw_boundary F x ht]
  exact MeasureTheory.Measure.dirac_apply_of_mem (by simp)

private noncomputable def halfLoss : Loss :=
  (⟨1/2, by constructor <;> norm_num⟩, ⟨1/2, by constructor <;> norm_num⟩)

private noncomputable def constantLossModel : Model where
  length := fun _ => 1
  length_pos := fun _ => zero_lt_one
  woodRate := fun _ => 1
  grassRate := fun _ => 1
  woodRate_pos := fun _ => zero_lt_one
  grassRate_pos := fun _ => zero_lt_one
  consumeWood := 1
  consumeGrass := 1
  growBrowser := 1
  growGrazer := 1
  coefficients_pos := by norm_num
  rate := fun p => p.1.2.val
  rate_continuous := by fun_prop
  rate_pos := fun p => p.1.2.property.1
  reference := fun _ => MeasureTheory.Measure.dirac halfLoss
  density := fun _ => 1
  density_continuous := continuous_const
  normalized := by simp

-- Test the full predicate with the source's Dirac law and density one, not just its scalar formula.
example : ¬ constantLossModel.persistent := by
  rintro ⟨aw, haw, ag, hag, ew, hew, eg, heg, dw, hdw, dg, hdg, h⟩
  apply no_uniform_grassDrift 1 1 (1/2) (1/2) hag.1
  refine ⟨eg, heg, fun w hw => ?_⟩
  have hI : ∀ᶠ g in 𝓝[>] (0 : ℝ), g ∈ Ioo 0 (min dg 1) :=
    Ioo_mem_nhdsGT (lt_min hdg zero_lt_one)
  filter_upwards [hI] with g hg
  let v : Biomass := (⟨w, hw⟩, ⟨g, hg.1, (hg.2.trans_le (min_le_right _ _)).le⟩)
  let k : Clock constantLossModel.length := ⟨(0, false), le_rfl, zero_lt_one⟩
  have hb := (h v k).2.1 (hg.2.trans_le (min_le_left _ _))
  have hμ : constantLossModel.markLaw v k = MeasureTheory.Measure.dirac halfLoss := by
    simp [Model.markLaw, constantLossModel]
  rw [hμ, MeasureTheory.integral_dirac] at hb
  simpa only [constantLossModel, v, halfLoss, grassDrift, one_mul, mul_one, one_div,
    Real.rpow_neg (show (0 : ℝ) ≤ 1 - (2 : ℝ)⁻¹ by norm_num) ag] using hb

-- A zero transition family cannot be substituted for the process transitions in (5.3):
-- it cannot dominate a component of positive mass at even one starting point.
example {m : Model} {b : Bool} (F : SeasonFlow m b)
    (Q : ProbabilityTheory.Kernel (State m b) (ℝ≥0 × State m b))
    [ProbabilityTheory.IsMarkovKernel Q] (x : State m b) {Y : Type*} [MetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (e : State m b ≃ᵐ Y) :
    ¬ HasRecurrenceCriterion F Q (fun _ => 0) e := by
  rintro ⟨⟨a, T, hpos, hdom⟩, _⟩
  have hle := (hdom univ MeasurableSet.univ).2 x
  simpa using (lt_of_lt_of_le (hpos x) hle)
