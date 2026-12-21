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

/-! ### A law in which the label does not determine the group -/

-- The positive label holds on `[0, 1/4] ∪ (1/2, 3/4]`, so each group/label cell has mass `1/4`.
private def quarterSet : Set ℝ := Iic (1 / 4 : ℝ) ∪ Ioc (1 / 2) (3 / 4)

private theorem measurableSet_quarterSet : MeasurableSet quarterSet :=
  measurableSet_Iic.union measurableSet_Ioc

open Classical in
private def quarterLabel : ℝ → Bool := quarterSet.piecewise (fun _ => true) (fun _ => false)

private theorem measurable_quarterLabel : Measurable quarterLabel :=
  measurable_const.piecewise measurableSet_quarterSet measurable_const

private theorem quarterLabel_true : quarterLabel ⁻¹' {true} = quarterSet := by
  ext x
  by_cases hx : x ∈ quarterSet <;> simp [quarterLabel, Set.piecewise, hx]

private theorem quarterLabel_false : quarterLabel ⁻¹' {false} = quarterSetᶜ := by
  ext x
  by_cases hx : x ∈ quarterSet <;> simp [quarterLabel, Set.piecewise, hx]

private theorem uniform_Ioc (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ 1) :
    uniform (Ioc a b) = ENNReal.ofReal (b - a) := by
  have h : Ioc a b ∩ Icc 0 1 = Ioc a b := by
    ext x
    simp only [mem_inter_iff, mem_Ioc, mem_Icc]
    constructor
    · rintro ⟨hx, _⟩
      exact hx
    · rintro ⟨hx₁, hx₂⟩
      exact ⟨⟨hx₁, hx₂⟩, by linarith, by linarith⟩
  rw [uniform, Measure.restrict_apply measurableSet_Ioc, h, Real.volume_Ioc]

private theorem uniform_lowerQuarter : uniform (Iic (1 / 4 : ℝ)) = ENNReal.ofReal (1 / 4) := by
  have h : Iic (1 / 4 : ℝ) ∩ Icc 0 1 = Icc 0 (1 / 4) := by
    ext x
    simp only [mem_inter_iff, mem_Iic, mem_Icc]
    constructor
    · rintro ⟨hx, hx₀, _⟩
      exact ⟨hx₀, hx⟩
    · rintro ⟨hx₀, hx⟩
      exact ⟨hx, hx₀, by linarith⟩
  rw [uniform, Measure.restrict_apply measurableSet_Iic, h, Real.volume_Icc, sub_zero]

private theorem uniform_upperQuarter : uniform (Ioi (3 / 4 : ℝ)) = ENNReal.ofReal (1 / 4) := by
  have h : Ioi (3 / 4 : ℝ) ∩ Icc 0 1 = Ioc (3 / 4) 1 := by
    ext x
    simp only [mem_inter_iff, mem_Ioi, mem_Icc, mem_Ioc]
    constructor
    · rintro ⟨hx, _, hx₁⟩
      exact ⟨hx, hx₁⟩
    · rintro ⟨hx, hx₁⟩
      exact ⟨hx, by linarith, hx₁⟩
  rw [uniform, Measure.restrict_apply measurableSet_Ioi, h, Real.volume_Ioc]
  norm_num

private theorem uniform_quarterSet : uniform quarterSet = ENNReal.ofReal (1 / 2) := by
  have hd : Disjoint (Iic (1 / 4 : ℝ)) (Ioc (1 / 2) (3 / 4)) :=
    Set.disjoint_left.2 fun x h₁ h₂ =>
      absurd (mem_Iic.1 h₁) (not_le.2 (by linarith [(mem_Ioc.1 h₂).1]))
  rw [quarterSet, measure_union hd measurableSet_Ioc, uniform_lowerQuarter,
    uniform_Ioc (1 / 2) (3 / 4) (by norm_num) (by norm_num), ← ENNReal.ofReal_add] <;> norm_num

private theorem cell_tt : Iic (1 / 2 : ℝ) ∩ quarterSet = Iic (1 / 4) := by
  ext x
  simp only [quarterSet, mem_inter_iff, mem_union, mem_Iic, mem_Ioc]
  constructor
  · rintro ⟨h₁, h₂ | ⟨h₃, _⟩⟩
    · exact h₂
    · linarith
  · intro h
    exact ⟨by linarith, Or.inl h⟩

private theorem cell_tf : Iic (1 / 2 : ℝ) ∩ quarterSetᶜ = Ioc (1 / 4) (1 / 2) := by
  ext x
  simp only [quarterSet, mem_inter_iff, mem_compl_iff, mem_union, mem_Iic, mem_Ioc, not_or]
  constructor
  · rintro ⟨h₁, h₂, _⟩
    exact ⟨not_le.1 h₂, h₁⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨h₂, not_le.2 h₁, fun ⟨h₃, _⟩ => absurd h₂ (not_le.2 h₃)⟩

private theorem cell_ft : Ioi (1 / 2 : ℝ) ∩ quarterSet = Ioc (1 / 2) (3 / 4) := by
  ext x
  simp only [quarterSet, mem_inter_iff, mem_union, mem_Ioi, mem_Iic, mem_Ioc]
  constructor
  · rintro ⟨h₁, h₂ | h₂⟩
    · exact absurd h₂ (not_le.2 (by linarith))
    · exact h₂
  · intro h
    exact ⟨h.1, Or.inr h⟩

private theorem cell_ff : Ioi (1 / 2 : ℝ) ∩ quarterSetᶜ = Ioi (3 / 4) := by
  ext x
  simp only [quarterSet, mem_inter_iff, mem_compl_iff, mem_union, mem_Ioi, mem_Iic, mem_Ioc,
    not_or]
  constructor
  · rintro ⟨h₁, _, h₃⟩
    exact not_le.1 fun h => h₃ ⟨h₁, h⟩
  · intro h
    exact ⟨by linarith, not_le.2 (by linarith), fun ⟨_, h₄⟩ => absurd h₄ (not_le.2 h)⟩

private def fourCells : GroupLabelLaw ℝ Bool where
  measure := uniform
  isProbability := inferInstance
  group := halfFlag
  label := quarterLabel
  measurable_group := measurable_halfFlag
  measurable_label := measurable_quarterLabel
  group_pos := twoGroups.group_pos

private theorem fourCells_cell (a y : Bool) :
    fourCells.measure (fourCells.classCell a y) = ENNReal.ofReal (1 / 4) := by
  change uniform (halfFlag ⁻¹' {a} ∩ quarterLabel ⁻¹' {y}) = _
  cases a <;> cases y
  · rw [halfFlag_false, quarterLabel_false, cell_ff, uniform_upperQuarter]
  · rw [halfFlag_false, quarterLabel_true, cell_ft,
      uniform_Ioc (1 / 2) (3 / 4) (by norm_num) (by norm_num)]
    norm_num
  · rw [halfFlag_true, quarterLabel_false, cell_tf,
      uniform_Ioc (1 / 4) (1 / 2) (by norm_num) (by norm_num)]
    norm_num
  · rw [halfFlag_true, quarterLabel_true, cell_tt, uniform_lowerQuarter]

-- Predicting the group fails equalized odds once the label does not determine the group.
example : ¬ fourCells.EqualizedOdds halfFlag := by
  rintro ⟨_, h⟩
  have hpos : 0 < uniform (quarterLabel ⁻¹' {true}) := by
    rw [quarterLabel_true, uniform_quarterSet]
    exact ENNReal.ofReal_pos.mpr (by norm_num)
  have hI := (h true hpos).measure_inter_preimage_eq_mul {true} {true}
    (measurableSet_singleton true) (measurableSet_singleton true)
  change ProbabilityTheory.cond uniform (quarterLabel ⁻¹' {true})
      (halfFlag ⁻¹' {true} ∩ halfFlag ⁻¹' {true}) =
    ProbabilityTheory.cond uniform (quarterLabel ⁻¹' {true}) (halfFlag ⁻¹' {true}) *
      ProbabilityTheory.cond uniform (quarterLabel ⁻¹' {true}) (halfFlag ⁻¹' {true}) at hI
  rw [inter_self, quarterLabel_true, halfFlag_true,
    ProbabilityTheory.cond_apply measurableSet_quarterSet, uniform_quarterSet,
    inter_comm quarterSet, cell_tt, uniform_lowerQuarter] at hI
  have hr := congrArg ENNReal.toReal hI
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv] at hr
  rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4)] at hr
  norm_num at hr

-- A constant score is balanced for both labels; the conditional means are compared.
example (y : Bool) : fourCells.ClassBalance (fun _ => halfScore) y := by
  have hpos (a : Bool) : 0 < fourCells.measure (fourCells.classCell a y) := by
    rw [fourCells_cell]
    exact ENNReal.ofReal_pos.mpr (by norm_num)
  refine ⟨measurable_const, hpos, fun a b => ?_⟩
  have ha := cond_isProbabilityMeasure (hpos a).ne'
  have hb := cond_isProbabilityMeasure (hpos b).ne'
  simp

private def groupScore (x : ℝ) : Set.Icc (0 : ℝ) 1 :=
  if halfFlag x then oneScore else ⟨0, le_rfl, zero_le_one⟩

private theorem measurable_groupScore : Measurable groupScore :=
  Measurable.ite (measurable_halfFlag (measurableSet_singleton true)) measurable_const
    measurable_const

-- The score `1` on group `true` and `0` on group `false` is not balanced for either label.
example (y : Bool) : ¬ fourCells.ClassBalance groupScore y := by
  rintro ⟨_, hpos, heq⟩
  have hcell (a : Bool) : MeasurableSet (fourCells.classCell a y) :=
    (measurable_halfFlag (measurableSet_singleton a)).inter
      (measurable_quarterLabel (measurableSet_singleton y))
  have hone : (fun ω => (groupScore ω : ℝ)) =ᵐ[ProbabilityTheory.cond fourCells.measure
      (fourCells.classCell true y)] fun _ => 1 :=
    ae_cond_of_forall_mem (hcell true) fun x hx => by
      have hxt : halfFlag x = true := hx.1
      simp [groupScore, hxt, oneScore]
  have hzero : (fun ω => (groupScore ω : ℝ)) =ᵐ[ProbabilityTheory.cond fourCells.measure
      (fourCells.classCell false y)] fun _ => 0 :=
    ae_cond_of_forall_mem (hcell false) fun x hx => by
      have hxf : halfFlag x = false := hx.1
      simp [groupScore, hxf]
  have h₁ := cond_isProbabilityMeasure (hpos true).ne'
  have h₀ := cond_isProbabilityMeasure (hpos false).ne'
  have h := heq true false
  rw [integral_congr_ae hone, integral_congr_ae hzero] at h
  simp at h

end

end Cslib.MachineLearning.Fairness
