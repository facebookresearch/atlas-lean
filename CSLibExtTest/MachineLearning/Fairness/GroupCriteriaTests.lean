/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Fairness.GroupCriteria
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Group criteria on a probability space supporting continuous scores -/

namespace Cslib.MachineLearning.Fairness

open MeasureTheory ProbabilityTheory Set

noncomputable section

private def uniform : Measure ℝ := volume.restrict (Icc 0 1)

private instance : IsProbabilityMeasure uniform := ⟨by
  rw [uniform, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Icc]
  norm_num⟩

private def law : GroupLabelLaw ℝ Unit where
  measure := uniform
  isProbability := inferInstance
  group := fun _ => ()
  label := fun _ => false
  measurable_group := measurable_const
  measurable_label := measurable_const
  group_pos := by
    intro a
    cases a
    change 0 < uniform ((fun _ : ℝ => ()) ⁻¹' {()})
    simp

private def score (x : ℝ) : Set.Icc (0 : ℝ) 1 :=
  ⟨min (max x 0) 1, le_min (le_max_right x 0) zero_le_one, min_le_right _ _⟩

private theorem measurable_score : Measurable score :=
  ((measurable_id.max measurable_const).min measurable_const).subtype_mk

-- The score is the identity on the support of the uniform law.
example (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) : (score x : ℝ) = x := by
  change min (max x 0) 1 = x
  rw [max_eq_left hx.1, min_eq_left hx.2]

-- This criterion is meaningful for the continuous score, not only for finite output types.
example : law.StatisticalParity score :=
  ⟨measurable_score, indepFun_const_right (μ := uniform) score ()⟩

example : law.EqualizedOdds score := by
  refine ⟨measurable_score, ?_⟩
  intro y hy
  let : IsProbabilityMeasure law.measure := law.isProbability
  let : IsProbabilityMeasure (ProbabilityTheory.cond law.measure (law.label ⁻¹' {y})) :=
    cond_isProbabilityMeasure hy.ne'
  exact indepFun_const_right score ()

private def zeroScore : ℝ → Set.Icc (0 : ℝ) 1 := fun _ => ⟨0, le_rfl, zero_le_one⟩

example : law.CalibrationWithinGroups zeroScore := by
  refine ⟨measurable_const, ?_⟩
  simp [law, zeroScore]

-- An empty positive class does not accidentally satisfy the positive-class balance criterion.
example : ¬ law.ClassBalance score true := by
  intro h
  have hm := h.2.1 ()
  change 0 < uniform ((fun _ : ℝ => ()) ⁻¹' {()} ∩ (fun _ : ℝ => false) ⁻¹' {true}) at hm
  simp at hm

end

end Cslib.MachineLearning.Fairness
