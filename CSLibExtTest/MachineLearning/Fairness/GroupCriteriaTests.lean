/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Fairness.GroupCriteria
import Mathlib.MeasureTheory.Integral.Bochner.Set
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

-- With a single group, every measurable output, the continuous score included, satisfies it.
example : law.StatisticalParity score :=
  ⟨measurable_score, indepFun_const_right (μ := uniform) score ()⟩

example : law.EqualizedOdds score := by
  refine ⟨measurable_score, ?_⟩
  intro y hy
  let : IsProbabilityMeasure (ProbabilityTheory.cond law.measure (law.label ⁻¹' {y})) :=
    cond_isProbabilityMeasure hy.ne'
  exact indepFun_const_right score ()

private def halfFlag : ℝ → Bool :=
  (Iic (1 / 2 : ℝ)).piecewise (fun _ => true) (fun _ => false)

private theorem measurable_halfFlag : Measurable halfFlag :=
  measurable_const.piecewise measurableSet_Iic measurable_const

private theorem halfFlag_true : halfFlag ⁻¹' {true} = Iic (1 / 2 : ℝ) := by
  ext x
  simp [halfFlag, Set.piecewise]

private theorem halfFlag_false : halfFlag ⁻¹' {false} = Ioi (1 / 2 : ℝ) := by
  ext x
  simp [halfFlag, Set.piecewise]

private theorem uniform_lowerHalf : uniform (Iic (1 / 2 : ℝ)) = ENNReal.ofReal (1 / 2) := by
  have h : Iic (1 / 2 : ℝ) ∩ Icc 0 1 = Icc 0 (1 / 2) := by
    ext x
    simp only [mem_inter_iff, mem_Iic, mem_Icc]
    constructor
    · rintro ⟨hx, hx₀, _⟩
      exact ⟨hx₀, hx⟩
    · rintro ⟨hx₀, hx⟩
      exact ⟨hx, hx₀, by linarith⟩
  rw [uniform, Measure.restrict_apply measurableSet_Iic, h, Real.volume_Icc, sub_zero]

private theorem uniform_upperHalf : uniform (Ioi (1 / 2 : ℝ)) = ENNReal.ofReal (1 / 2) := by
  have h : Ioi (1 / 2 : ℝ) ∩ Icc 0 1 = Ioc (1 / 2) 1 := by
    ext x
    simp only [mem_inter_iff, mem_Ioi, mem_Icc, mem_Ioc]
    constructor
    · rintro ⟨hx, _, hx₁⟩
      exact ⟨hx, hx₁⟩
    · rintro ⟨hx, hx₁⟩
      exact ⟨hx, by linarith, hx₁⟩
  rw [uniform, Measure.restrict_apply measurableSet_Ioi, h, Real.volume_Ioc]
  norm_num

private def twoGroups : GroupLabelLaw ℝ Bool where
  measure := uniform
  isProbability := inferInstance
  group := halfFlag
  label := halfFlag
  measurable_group := measurable_halfFlag
  measurable_label := measurable_halfFlag
  group_pos := by
    intro y
    cases y
    · rw [halfFlag_false, uniform_upperHalf]
      exact ENNReal.ofReal_pos.mpr (by norm_num)
    · rw [halfFlag_true, uniform_lowerHalf]
      exact ENNReal.ofReal_pos.mpr (by norm_num)

-- Predicting the label is independent of the group within each label class.
example : twoGroups.EqualizedOdds halfFlag := by
  refine ⟨measurable_halfFlag, ?_⟩
  intro y hy
  let μy := ProbabilityTheory.cond twoGroups.measure (twoGroups.label ⁻¹' {y})
  let : IsProbabilityMeasure μy := cond_isProbabilityMeasure hy.ne'
  have hconst : halfFlag =ᵐ[μy] fun _ => y :=
    ae_cond_of_forall_mem (measurable_halfFlag (measurableSet_singleton y))
      (fun _ hx => hx)
  exact (indepFun_const_right (μ := μy) (fun _ : ℝ => y) y).congr hconst.symm hconst.symm

-- Without conditioning, the same prediction is not independent of the group.
example : ¬ twoGroups.StatisticalParity halfFlag := by
  intro h
  have heq := h.2.measure_inter_preimage_eq_mul {true} {true}
    (measurableSet_singleton true) (measurableSet_singleton true)
  change uniform (halfFlag ⁻¹' {true} ∩ halfFlag ⁻¹' {true}) =
    uniform (halfFlag ⁻¹' {true}) * uniform (halfFlag ⁻¹' {true}) at heq
  rw [inter_self, halfFlag_true, uniform_lowerHalf] at heq
  have hr := congrArg ENNReal.toReal heq
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : 0 ≤ (1 / 2 : ℝ))] at hr
  norm_num at hr

private def nonzeroLabels : GroupLabelLaw ℝ Unit :=
  { law with label := halfFlag, measurable_label := measurable_halfFlag }

private theorem meanHalf : (∫ x, (if halfFlag x then (1 : ℝ) else 0) ∂uniform) = 1 / 2 := by
  have h : (fun x => if halfFlag x then (1 : ℝ) else 0) = (Iic (1 / 2 : ℝ)).indicator 1 := by
    funext x
    simp [halfFlag, Set.piecewise, Set.indicator]
  rw [h, integral_indicator_one measurableSet_Iic, measureReal_def, uniform_lowerHalf,
    ENNReal.toReal_ofReal (by norm_num : 0 ≤ (1 / 2 : ℝ))]

private theorem constant_condExp (c : Icc (0 : ℝ) 1) :
    MeasureTheory.condExp (MeasurableSpace.comap (fun _ : ℝ => (c, ())) inferInstance)
      uniform (fun x => if halfFlag x then (1 : ℝ) else 0) = fun _ => 1 / 2 := by
  rw [MeasurableSpace.comap_const, condExp_bot, meanHalf]

private def halfScore : Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩

-- The nonzero calibrated score requires the actual (nonzero) conditional expectation.
example : nonzeroLabels.CalibrationWithinGroups (fun _ => halfScore) := by
  refine ⟨measurable_const, ?_⟩
  change MeasureTheory.condExp (MeasurableSpace.comap (fun _ : ℝ => (halfScore, ())) inferInstance)
    uniform (fun x => if halfFlag x then (1 : ℝ) else 0) =ᵐ[uniform] fun _ => (1 / 2 : ℝ)
  rw [constant_condExp]

private def oneScore : Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩

example : ¬ nonzeroLabels.CalibrationWithinGroups (fun _ => oneScore) := by
  intro h
  have heq := h.2
  change MeasureTheory.condExp (MeasurableSpace.comap (fun _ : ℝ => (oneScore, ())) inferInstance)
    uniform (fun x => if halfFlag x then (1 : ℝ) else 0) =ᵐ[uniform] fun _ => (1 : ℝ) at heq
  rw [constant_condExp] at heq
  obtain ⟨_, hx⟩ := heq.exists
  norm_num at hx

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
