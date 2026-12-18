/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Diffusion.DominanceSweepFixationTimeMeanIncomplete

/-! # Tests for the mean length of an incompletely dominant sweep -/

open MeasureTheory Filter Set Real Asymptotics
open scoped NNReal
open Domains.Biology.PopulationGenetics.Diffusion.DominanceSweep
open WantedExt.Biology.PopulationGenetics.Diffusion.DominanceSweepWanted

example (Ω : Type) [mΩ : MeasurableSpace Ω] (ℱ : ℝ → Filtration ℝ≥0 mΩ) (μ : ℝ → Measure Ω)
    (hμ : ∀ α, IsProbabilityMeasure (μ α)) (X : ℝ → ℝ≥0 → Ω → ℝ)
    (hX : ∀ α, 0 < α →
      IsWrightFisherDriftSolution (conditionedSweepDrift α (1 / 2)) (ℱ α) (μ α) (X α))
    (hX0 : ∀ α, 0 < α → ∀ᵐ ω ∂μ α, X α 0 ω = 0) :
    (fun α => ∫ ω, (fixationTime (X α) ω : ℝ) ∂μ α -
      4 * (log α + eulerMascheroniConstant) / α) =o[atTop] fun α => 1 / α := by
  have h := fixationTime_mean_incomplete (1 / 2) (by constructor <;> norm_num)
    Ω ℱ μ hμ X hX hX0
  refine h.congr' ?_ (EventuallyEq.rfl)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
  have hlog : log (2 * α) + log (1 / 2) = log α := by
    rw [← log_mul (mul_pos two_pos hα).ne' (by norm_num),
      show 2 * α * (1 / 2) = α by ring]
  have hconst : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hconst, ← hlog]
  ring

example (Ω : Type) [mΩ : MeasurableSpace Ω] (ℱ : ℝ → Filtration ℝ≥0 mΩ) (μ : ℝ → Measure Ω)
    (hμ : ∀ α, IsProbabilityMeasure (μ α)) (X : ℝ → ℝ≥0 → Ω → ℝ)
    (hX : ∀ α, 0 < α →
      IsWrightFisherDriftSolution (conditionedSweepDrift α (1 / 4)) (ℱ α) (μ α) (X α))
    (hX0 : ∀ α, 0 < α → ∀ᵐ ω ∂μ α, X α 0 ω = 0) :
    (fun α => ∫ ω, (fixationTime (X α) ω : ℝ) ∂μ α -
      (16 / 3) * (log (2 * α) + eulerMascheroniConstant +
        (5 / 4) * log (1 / 4) - (1 / 4) * log (3 / 4)) / α) =o[atTop] fun α => 1 / α := by
  have h := fixationTime_mean_incomplete (1 / 4) (by constructor <;> norm_num)
    Ω ℱ μ hμ X hX hX0
  refine h.congr' (Eventually.of_forall fun α => ?_) (EventuallyEq.rfl)
  rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num]
  ring
