/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Transcriptomics.MetabolicLabellingKinetics

/-!
# Tests for metabolic-labelling kinetics of new and total RNA

The pulse ODEs, initial conditions, steady-state slope relation, one-shot estimators,
pulse-series monotonicity and limit, log-linear identity, and chase ODE are exercised on
synthesis rate `2`, degradation rate `1`, labelling efficiency `1/2`, initial total RNA `5`
(`2` at steady state) and initial chase RNA `3`, at labelling times `1` and `2` and over the
three-point series `Fin 3`. Corollaries derive steady-state invariance of total RNA, the
logarithm value at time `2`, eventual boundedness of the unit slope, and positivity of the
unit slope at time `1`.

Sources: X. Qiu, Y. Zhang, J. D. Martin-Rufino, C. Weng, S. Hosseinzadeh, D. Yang,
A. N. Pogson, M. Y. Hein, K. H. J. Min, L. Wang, et al., "Mapping transcriptomic vector
fields of single cells", Cell 185 (2022), https://doi.org/10.1016/j.cell.2021.12.045,
STAR Methods (Model 2 and its solutions, "One-shot experiment", "Kinetics (pulse)
experiment"); F. Erhard, M. A. P. Baptista, T. Krammer, et al., "scSLAM-seq reveals core
features of transcription dynamics in single cells", Nature 571 (2019), 419–423,
https://doi.org/10.1038/s41586-019-1369-y.
-/

namespace DomainsTest.Biology.MetabolicLabellingKinetics

open Filter Topology
open WantedExt.Biology.MetabolicLabellingKineticsWanted

/-- Synthesis rate `2` is nonnegative. -/
private theorem hα_nonneg : (0 : ℝ) ≤ 2 := by norm_num

/-- Degradation rate `1` is positive. -/
private theorem hγ_pos : (0 : ℝ) < 1 := by norm_num

/-- Labelling efficiency `1 / 2` is positive. -/
private theorem hρ_pos : (0 : ℝ) < 1 / 2 := by norm_num

/-- Labelling efficiency `1 / 2` is at most `1`. -/
private theorem hρ_le : (1 / 2 : ℝ) ≤ 1 := by norm_num

example : HasDerivAt (labelledRNA 2 1 (1 / 2))
    ((1 / 2) * 2 - 1 * labelledRNA 2 1 (1 / 2) 1) 1 := by
  have h := metabolic_labelling_kinetics 2 1 (1 / 2) 5 3 hα_nonneg hγ_pos hρ_pos hρ_le
  exact h.1 1 (by norm_num)

example : HasDerivAt (totalRNA 2 1 5) (2 - 1 * totalRNA 2 1 5 1) 1 := by
  have h := metabolic_labelling_kinetics 2 1 (1 / 2) 5 3 hα_nonneg hγ_pos hρ_pos hρ_le
  exact h.2.1 1 (by norm_num)

example : labelledRNA 2 1 (1 / 2) 0 = 0 := by
  have h := metabolic_labelling_kinetics 2 1 (1 / 2) 5 3 hα_nonneg hγ_pos hρ_pos hρ_le
  exact h.2.2.1

example : totalRNA 2 1 5 0 = 5 := by
  have h := metabolic_labelling_kinetics 2 1 (1 / 2) 5 3 hα_nonneg hγ_pos hρ_pos hρ_le
  exact h.2.2.2.1

/-- Total RNA started at `2 / 1` stays there for all time. -/
private theorem total_steady (t : ℝ) : totalRNA 2 1 2 t = 2 / 1 := by
  unfold totalRNA
  ring

example (t : ℝ) :
    labelledRNA 2 1 (1 / 2) t = labelSlope (1 / 2) 1 t * totalRNA 2 1 2 t := by
  have h := metabolic_labelling_kinetics 2 1 (1 / 2) 2 3 hα_nonneg hγ_pos hρ_pos hρ_le
  exact h.2.2.2.2.1 t (total_steady t)

example : (1 : ℝ) = -(1 / 2) * Real.log (1 - labelSlope 1 1 2) := by
  have h := metabolic_labelling_kinetics 2 1 (1 / 2) 5 3 hα_nonneg hγ_pos hρ_pos hρ_le
  exact h.2.2.2.2.2.1 2 (by norm_num)

example : (2 : ℝ) = 1 * labelledRNA 2 1 1 2 / (1 - Real.exp (-1 * 2)) := by
  have h := metabolic_labelling_kinetics 2 1 (1 / 2) 5 3 hα_nonneg hγ_pos hρ_pos hρ_le
  exact h.2.2.2.2.2.2.1 2 (by norm_num)

example : (2 : ℝ) = 1 / labelSlope 1 1 2 * labelledRNA 2 1 1 2 := by
  have h := metabolic_labelling_kinetics 2 1 (1 / 2) 5 3 hα_nonneg hγ_pos hρ_pos hρ_le
  exact h.2.2.2.2.2.2.2.1 2 (by norm_num)

example : 2 - 1 * totalRNA 2 1 5 2 =
    1 / labelSlope 1 1 2 * labelledRNA 2 1 1 2 - 1 * totalRNA 2 1 5 2 := by
  have h := metabolic_labelling_kinetics 2 1 (1 / 2) 5 3 hα_nonneg hγ_pos hρ_pos hρ_le
  exact h.2.2.2.2.2.2.2.2.1 2 (by norm_num)

/-- The three labelling times `0, 1, 2` are strictly increasing. -/
private theorem times_mono : StrictMono (fun j : Fin 3 => (j.val : ℝ)) := by
  intro a b hab
  exact Nat.cast_lt.mpr hab

/-- The unit slopes over the three labelling times are strictly increasing. -/
private theorem slope_mono3 :
    StrictMono (fun j : Fin 3 => labelSlope 1 1 ((j.val : ℝ))) := by
  have h := metabolic_labelling_kinetics 2 1 (1 / 2) 5 3 hα_nonneg hγ_pos hρ_pos hρ_le
  exact h.2.2.2.2.2.2.2.2.2.1 3 _ times_mono

/-- The unit slope at time `0` vanishes. -/
private theorem slope_at_zero : labelSlope 1 1 0 = 0 := by
  unfold labelSlope
  simp

/-- The unit slope at time `1` is positive, from strict increase off `0`. -/
private theorem slope_pos_one : 0 < labelSlope 1 1 1 := by
  have hlt := slope_mono3 (show (0 : Fin 3) < 1 by decide)
  have h0 : ((0 : Fin 3).val : ℝ) = 0 := by simp
  have h1 : ((1 : Fin 3).val : ℝ) = 1 := by simp
  simp only [h0, h1] at hlt
  rw [← slope_at_zero]
  exact hlt

example : Tendsto (labelSlope 1 1) atTop (𝓝 1) := by
  have h := metabolic_labelling_kinetics 2 1 (1 / 2) 5 3 hα_nonneg hγ_pos hρ_pos hρ_le
  exact h.2.2.2.2.2.2.2.2.2.2.1

example : ∀ᶠ t in atTop, labelSlope 1 1 t < 2 := by
  have h := metabolic_labelling_kinetics 2 1 (1 / 2) 5 3 hα_nonneg hγ_pos hρ_pos hρ_le
  have h12 : (1 : ℝ) < 2 := by norm_num
  exact h.2.2.2.2.2.2.2.2.2.2.1.eventually (gt_mem_nhds h12)

example : Real.log (1 - labelSlope 1 1 2) = -2 := by
  have h := metabolic_labelling_kinetics 2 1 (1 / 2) 5 3 hα_nonneg hγ_pos hρ_pos hρ_le
  have hlog := h.2.2.2.2.2.2.2.2.2.2.2.1 2
  linarith

example : HasDerivAt (chaseRNA 1 3) (-1 * chaseRNA 1 3 1) 1 := by
  have h := metabolic_labelling_kinetics 2 1 (1 / 2) 5 3 hα_nonneg hγ_pos hρ_pos hρ_le
  exact h.2.2.2.2.2.2.2.2.2.2.2.2.1 1 (by norm_num)

example : chaseRNA 1 3 0 = 3 := by
  have h := metabolic_labelling_kinetics 2 1 (1 / 2) 5 3 hα_nonneg hγ_pos hρ_pos hρ_le
  exact h.2.2.2.2.2.2.2.2.2.2.2.2.2

end DomainsTest.Biology.MetabolicLabellingKinetics
