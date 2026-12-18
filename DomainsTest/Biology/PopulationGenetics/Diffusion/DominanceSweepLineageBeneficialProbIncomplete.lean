/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Diffusion.DominanceSweepLineageBeneficialProbIncomplete

/-!
# Tests for the single-lineage limit
-/

open MeasureTheory Filter Set Real Asymptotics
open scoped Topology NNReal
open Domains.Biology.PopulationGenetics.Diffusion.DominanceSweep
open WantedExt.Biology.PopulationGenetics.Diffusion.DominanceSweepWanted

/-- At dominance one third and scaled recombination rate two, the limiting probability is
`exp (-6)`. -/
example (Ω : Type) [mΩ : MeasurableSpace Ω] (ℱ : ℝ → Filtration ℝ≥0 mΩ)
    (μ : ℝ → Measure Ω) (hμ : ∀ α, IsProbabilityMeasure (μ α))
    (X : ℝ → ℝ≥0 → Ω → ℝ)
    (hX : ∀ α, 0 < α →
      IsWrightFisherDriftSolution (conditionedSweepDrift α (1 / 3)) (ℱ α) (μ α) (X α))
    (hX₀ : ∀ α, 0 < α → ∀ᵐ ω ∂μ α, X α 0 ω = 0) :
    Tendsto (fun α => ∫ ω, lineageBeneficialProb (2 * α / log α) (fixationTime (X α) ω)
        (fun t => X α (Real.toNNReal t) ω) (fixationTime (X α) ω) ∂μ α)
      atTop (𝓝 (exp (-6))) := by
  have hρ : Tendsto (fun α : ℝ => (2 * α / log α) * log α / α) atTop (𝓝 2) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with α hα
    have hα₀ : 0 < α := zero_lt_one.trans hα
    field_simp [hα₀.ne', (log_pos hα).ne']
  simpa only [show -(2 / (1 / 3 : ℝ)) = -6 by norm_num] using
    lineageBeneficialProb_incomplete (1 / 3) (by norm_num [mem_Ioo]) 2 (by norm_num)
      _ hρ Ω ℱ μ hμ X hX hX₀

/-- Adding a constant to the recombination rate leaves the limit at dominance three quarters
and scaled recombination rate three equal to `exp (-4)`. -/
example (Ω : Type) [mΩ : MeasurableSpace Ω] (ℱ : ℝ → Filtration ℝ≥0 mΩ)
    (μ : ℝ → Measure Ω) (hμ : ∀ α, IsProbabilityMeasure (μ α))
    (X : ℝ → ℝ≥0 → Ω → ℝ)
    (hX : ∀ α, 0 < α →
      IsWrightFisherDriftSolution (conditionedSweepDrift α (3 / 4)) (ℱ α) (μ α) (X α))
    (hX₀ : ∀ α, 0 < α → ∀ᵐ ω ∂μ α, X α 0 ω = 0) :
    Tendsto (fun α => ∫ ω, lineageBeneficialProb (3 * α / log α + 1) (fixationTime (X α) ω)
        (fun t => X α (Real.toNNReal t) ω) (fixationTime (X α) ω) ∂μ α)
      atTop (𝓝 (exp (-4))) := by
  have hlog : Tendsto (fun α : ℝ => log α / α) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hscaled : Tendsto (fun α : ℝ => 3 + log α / α) atTop (𝓝 3) := by
    simpa only [add_zero] using hlog.const_add 3
  have hρ : Tendsto (fun α : ℝ => (3 * α / log α + 1) * log α / α) atTop (𝓝 3) := by
    refine hscaled.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with α hα
    have hα₀ : 0 < α := zero_lt_one.trans hα
    field_simp [hα₀.ne', (log_pos hα).ne']
  simpa only [show -(3 / (3 / 4 : ℝ)) = -4 by norm_num] using
    lineageBeneficialProb_incomplete (3 / 4) (by norm_num [mem_Ioo]) 3 (by norm_num)
      _ hρ Ω ℱ μ hμ X hX hX₀
