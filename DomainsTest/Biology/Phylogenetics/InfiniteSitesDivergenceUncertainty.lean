/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.InfiniteSitesDivergenceUncertainty
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for infinite-sites widths

With equal prior fossil masses at ages 1 and 2 and an independent clock rate in `{1, 2}`,
conditioning on `rate * age = 2` leaves the two outcomes `(2, 1)` and `(1, 2)`.
Thus their posterior age masses equal the prior probabilities of rates 2 and 1, respectively.
The two tests distinguish a genuinely positive width from a zero central width despite residual
variation. Neither example changes the fossil calibration or the observed substitution height.
-/

open MeasureTheory ProbabilityTheory Phylogenetics Set

private noncomputable def twoAges (p : ℝ) : Measure ℝ :=
  ENNReal.ofReal p • Measure.dirac 1 + ENNReal.ofReal (1 - p) • Measure.dirac 2

private theorem twoAges_quantile (p q : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1)
    (hq : q ∈ Ioo (0 : ℝ) 1) :
    cdfQuantile (twoAges p) q = if q ≤ p then 1 else 2 := by
  have hp' := sub_nonneg.mpr hp.2.le
  letI : IsProbabilityMeasure (twoAges p) := ⟨by
    simp [twoAges, Measure.add_apply, Measure.smul_apply, ← ENNReal.ofReal_add hp.1.le hp']⟩
  have hF (x : ℝ) : cdf (twoAges p) x =
      (if 1 ≤ x then p else 0) + (if 2 ≤ x then 1 - p else 0) := by
    rw [cdf_eq_real, measureReal_def]
    by_cases h₁ : (1 : ℝ) ≤ x <;> by_cases h₂ : (2 : ℝ) ≤ x <;>
      simp [twoAges, Measure.add_apply, Measure.smul_apply,
        Measure.dirac_apply' _ measurableSet_Iic, Set.indicator_apply, h₁, h₂,
        ENNReal.toReal_add, hp.1.le, hp']
  have he (x : ℝ) : cdfQuantile (twoAges p) q ≤ x ↔ (if q ≤ p then 1 else 2 : ℝ) ≤ x := by
    rw [cdfQuantile_le_iff _ hq, hF]
    have := hq.1
    have := hq.2
    split_ifs <;> constructor <;> intro h <;> linarith
  exact le_antisymm ((he _).2 le_rfl) ((he _).1 le_rfl)

-- Both ages fall in the central interval for an equiprobable rate prior.
example : equalTailedWidth95 (twoAges (1 / 2)) = 1 := by
  unfold equalTailedWidth95
  rw [twoAges_quantile _ _ (by norm_num) (by norm_num),
    twoAges_quantile _ _ (by norm_num) (by norm_num)]
  norm_num

-- Both endpoints are 1 even though the other age still has posterior mass 1/100.
example : equalTailedWidth95 (twoAges (99 / 100)) = 0 := by
  unfold equalTailedWidth95
  rw [twoAges_quantile _ _ (by norm_num) (by norm_num),
    twoAges_quantile _ _ (by norm_num) (by norm_num)]
  norm_num

-- Two internal nodes with substitution heights 1 and 1/2 share an unknown rate.
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω → ℝ) (hT : Integrable T μ) (hp : ∀ ω, 0 < T ω) :
    equalTailedWidth95 (μ.map (fun ω ↦ T ω / 2)) = equalTailedWidth95 (μ.map T) / 2 := by
  let d : Bool → ℝ := fun b ↦ if b then 1 else 1 / 2
  let age : Bool → Ω → ℝ := fun b ω ↦ if b then T ω else T ω / 2
  have hd : ∀ b, 0 < d b := by intro b; cases b <;> norm_num [d]
  have hclock : ∀ᵐ ω ∂μ, 0 < (T ω)⁻¹ ∧ ∀ b, (T ω)⁻¹ * age b ω = d b := by
    filter_upwards with ω
    refine ⟨inv_pos.mpr (hp ω), ?_⟩
    intro b
    cases b <;> simp [d, age, ← mul_div_assoc, (hp ω).ne']
  have h := ((strictClock_infiniteSites μ true d (fun ω ↦ (T ω)⁻¹) age hd hclock hT).2.2 false).2.1
  simpa [d, age, div_eq_mul_inv, mul_comm] using h
