/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Economics.Trade.QualityNestedLogit

/-!
# Tests for the model of income distribution and product quality

Every variety has a positive share within its quality, and these shares add up to one over the
varieties of a quality. The shares of the quality levels at any income add up to one. Under a
probability measure, the fraction of individuals who choose a variety is at most one.
-/

open MeasureTheory Economics.QualityNestedLogit
open scoped ENNReal

variable {J : Type*} [Fintype J] [DecidableEq J]

private theorem mem_varietiesOf_self (quality : J → ℝ) (j : J) :
    j ∈ varietiesOf quality (quality j) := by
  simp [varietiesOf]

private theorem withinQualityShare_pos (quality : J → ℝ) (θ : ℝ → ℝ) (p : J → ℝ) (j : J) :
    0 < withinQualityShare quality θ p j :=
  div_pos (Real.exp_pos _)
    (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨j, mem_varietiesOf_self quality j⟩)

private theorem sum_withinQualityShare (quality : J → ℝ) (θ : ℝ → ℝ) (p : J → ℝ) (j₀ : J) :
    ∑ j ∈ varietiesOf quality (quality j₀), withinQualityShare quality θ p j = 1 := by
  have hq : ∀ j ∈ varietiesOf quality (quality j₀), quality j = quality j₀ :=
    fun j hj ↦ (Finset.mem_filter.1 hj).2
  rw [Finset.sum_congr rfl fun j hj ↦ by rw [withinQualityShare, hq j hj], ← Finset.sum_div]
  have hpos : 0 < ∑ l ∈ varietiesOf quality (quality j₀),
      Real.exp (-quality j₀ * p l / θ (quality j₀)) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨j₀, mem_varietiesOf_self quality j₀⟩
  rw [div_eq_one_iff_eq hpos.ne']
  exact Finset.sum_congr rfl fun l _ ↦ by congr 1; ring

private theorem sum_qualityShare [Nonempty J] (quality : J → ℝ) (θ : ℝ → ℝ) (p : J → ℝ)
    (y : ℝ) : ∑ q ∈ qualityLevels quality, qualityShare quality θ p y q = 1 := by
  unfold qualityShare
  rw [← Finset.sum_div]
  refine div_self (Finset.sum_pos (fun q hq ↦ Real.rpow_pos_of_pos ?_ _) ?_).ne'
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
    exact Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨j, mem_varietiesOf_self quality j⟩
  · exact Finset.univ_nonempty.image quality

private theorem choiceProbability_le_one (μ : Measure (J → ℝ)) [IsProbabilityMeasure μ]
    (quality : J → ℝ) (p : J → ℝ) (y : ℝ) (j : J) :
    choiceProbability μ quality p y j ≤ 1 :=
  prob_le_one
