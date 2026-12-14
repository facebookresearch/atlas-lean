/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Renewal.ElementaryRate
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi

/-! # Renewal epochs with ties -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal

private noncomputable def quarter : unitInterval := ⟨1 / 4, by constructor <;> norm_num⟩

local notation "ν" => bernoulliMeasure (1 : ℝ≥0) 0 quarter
local notation "P" => Measure.infinitePi (fun _ : ℕ ↦ ν)

private lemma coord_law (i : ℕ) : HasLaw (fun ω : ℕ → ℝ≥0 ↦ ω i) ν P :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) i).hasLaw

private noncomputable def renewals : RenewalProcess P where
  gap i ω := ω i
  measurable_gap i := NNReal.continuous_coe.measurable.comp (measurable_pi_apply i)
  gap_nonneg _ _ := NNReal.coe_nonneg _
  indep_gap := iIndepFun_infinitePi (X := fun (_ : ℕ) (x : ℝ≥0) ↦ (x : ℝ))
    (fun _ ↦ NNReal.continuous_coe.measurable)
  identDistrib_gap i := ((coord_law i).identDistrib (coord_law 0)).comp
    NNReal.continuous_coe.measurable
  measure_gap_pos := by
    change 0 < P {ω | 0 < ω 0}
    rw [(coord_law 0).measure_eq (p := fun x ↦ 0 < x) measurableSet_Ioi]
    change 0 < ν (Ioi 0)
    rw [bernoulliMeasure_apply_of_mem_of_notMem quarter measurableSet_Ioi
      (by norm_num : (1 : ℝ≥0) ∈ Ioi 0) (by simp : (0 : ℝ≥0) ∉ Ioi 0)]
    rw [ENNReal.coe_nnreal_eq]
    change 0 < ENNReal.ofReal (1 / 4)
    positivity

-- Each gap is zero with probability 3/4 and one with probability 1/4. Renewals at the same
-- time count separately: the rate is four, not one per occupied integer time.
example : ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ (PoissonProcess.count renewals.gap t ω : ℝ) / t)
    atTop (𝓝 4) := by
  have hi : Integrable (renewals.gap 0) P := (coord_law 0).integrable_comp
    (integrable_bernoulliMeasure _ _ _ (fun x : ℝ≥0 ↦ (x : ℝ)))
  have hm : (∫ ω, renewals.gap 0 ω ∂P) = 1 / 4 := by
    change (∫ ω, ((fun x : ℝ≥0 ↦ (x : ℝ)) ∘ (fun w : ℕ → ℝ≥0 ↦ w 0)) ω ∂P) = _
    rw [(coord_law 0).integral_comp NNReal.continuous_coe.measurable.aestronglyMeasurable,
      integral_bernoulliMeasure]
    norm_num [quarter]
  have h := renewals.ae_tendsto_count_div (renewals.isPositiveRecurrent_iff_integrable.mpr hi)
  rw [renewals.rate_eq_inv_toReal_meanGap, renewals.meanGap_eq_of_integrable hi, hm] at h
  norm_num at h
  exact h
