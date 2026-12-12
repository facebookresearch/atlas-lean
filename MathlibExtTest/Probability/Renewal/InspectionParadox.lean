/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Renewal.InspectionParadox
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi

/-! # Inspection bias for two equally probable positive gaps -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal

private noncomputable def half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
local notation "ν" => bernoulliMeasure (1 : ℝ≥0) 3 half
local notation "P" => Measure.infinitePi (fun _ : ℕ ↦ ν)

private lemma coord (i : ℕ) : HasLaw (fun ω : ℕ → ℝ≥0 ↦ ω i) ν P :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) i).hasLaw

private lemma positive : ∀ᵐ ω ∂P, 0 < ω 0 := by
  apply (mem_ae_iff_prob_eq_one ((measurable_pi_apply 0) measurableSet_Ioi)).mpr
  change P {ω | 0 < ω 0} = 1
  rw [(coord 0).measure_eq (p := fun x ↦ 0 < x) measurableSet_Ioi]
  change ν (Ioi 0) = 1
  exact bernoulliMeasure_apply_of_mem_of_mem half measurableSet_Ioi (by norm_num) (by norm_num)

private noncomputable def renewals : RenewalProcess P where
  gap i ω := ω i
  measurable_gap i := NNReal.continuous_coe.measurable.comp (measurable_pi_apply i)
  gap_nonneg _ _ := NNReal.coe_nonneg _
  indep_gap := iIndepFun_infinitePi (X := fun (_ : ℕ) (x : ℝ≥0) ↦ (x : ℝ))
    (fun _ ↦ NNReal.continuous_coe.measurable)
  identDistrib_gap i := ((coord i).identDistrib (coord 0)).comp NNReal.continuous_coe.measurable
  measure_gap_pos := by
    change 0 < P {ω | 0 < ω 0}
    exact zero_lt_one.trans_eq ((mem_ae_iff_prob_eq_one
      ((measurable_pi_apply 0) measurableSet_Ioi)).mp positive).symm

-- Half of the cycles are short, but only a quarter of the time belongs to short cycles.
-- The temporal mean of the covering length is 5/2 rather than the ordinary gap mean 2.
example : ∀ᵐ ω ∂P,
    Tendsto (fun t : ℝ≥0 ↦ (∫ s in Ico 0 (t : ℝ),
      if renewals.coveringLength ω s ≤ 1 then (1 : ℝ) else 0) / t) atTop (𝓝 (1 / 4)) ∧
    Tendsto (fun t : ℝ≥0 ↦ (∫ s in Ico 0 (t : ℝ), renewals.coveringLength ω s) / t)
      atTop (𝓝 (5 / 2)) := by
  let X := renewals.gap 0
  have expct (g : ℝ≥0 → ℝ) (hg : Measurable g) :
      (∫ ω, g (ω 0) ∂P) = (g 1 + g 3) / 2 := by
    change (∫ ω, (g ∘ (fun w : ℕ → ℝ≥0 ↦ w 0)) ω ∂P) = _
    rw [(coord 0).integral_comp hg.aestronglyMeasurable, integral_bernoulliMeasure]
    simp [half]; ring
  have hi := (coord 0).integrable_comp (integrable_bernoulliMeasure _ _ _ (fun u : ℝ≥0 ↦ (u : ℝ)))
  have h := renewals.inspection_paradox positive hi
  have hm : (∫ ω, X ω ∂P) = 2 := (expct _ NNReal.continuous_coe.measurable).trans (by norm_num)
  have h2 : (∫ ω, X ω ^ 2 ∂P) = 5 :=
    (expct (fun u ↦ (u : ℝ) ^ 2) (by fun_prop)).trans (by norm_num)
  have hs : Integrable (fun ω ↦ X ω ^ 2) P := (coord 0).integrable_comp
    (integrable_bernoulliMeasure _ _ _ (fun u : ℝ≥0 ↦ (u : ℝ) ^ 2))
  have hsmall : (∫ ω in X ⁻¹' Iic 1, X ω ∂P) = 1 / 2 := by
    rw [← integral_indicator ((renewals.measurable_gap 0) measurableSet_Iic)]
    let g := fun u : ℝ≥0 ↦ if (u : ℝ) ≤ 1 then (u : ℝ) else 0
    have eqn (ω) : (X ⁻¹' Iic 1).indicator X ω = g (ω 0) := by
      change (X ⁻¹' Iic 1).indicator X ω = (if X ω ≤ 1 then X ω else 0)
      by_cases hω : X ω ≤ 1 <;> simp [Set.indicator, hω]
    rw [show (X ⁻¹' Iic 1).indicator X = (fun ω ↦ g (ω 0)) from funext eqn]
    rw [expct g (Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
      (by fun_prop) measurable_const)]; norm_num [g]
  obtain ⟨_, hc, hs', _⟩ := h
  obtain ⟨hg, hocc⟩ := hc 1
  filter_upwards [hocc, (hs' hs).1] with ω ha hb
  rw [hg, hsmall, hm] at ha
  rw [h2, hm] at hb
  exact ⟨by convert ha using 2; norm_num, hb⟩
