/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.StatisticalQueryDimension
import MathlibExt.Probability.ProbabilityMassFunction.RadonNikodym
import Mathlib.Tactic.NormNum

/-! # Boundary cases for VSTAT replies and decision witnesses -/

open MeasureTheory
open scoped ENNReal
open MathlibExt.Probability.Statistics.StatisticalQueryDimension

namespace MathlibExtTest.Probability.Statistics.StatisticalQueryDimension

variable {Ω : Type*} [MeasurableSpace Ω]

-- A constant-zero query can get a negative reply; the source relation does not clip replies.
example (D : Measure Ω) [IsProbabilityMeasure D] {t : ℝ} (ht : 0 < t) :
    VSTATReply D t (fun _ => 0) (-(1 / t)) := by
  have htol : 0 ≤ (1 : ℝ) / t := div_nonneg zero_le_one ht.le
  exact ⟨inferInstance, ht, measurable_const, fun _ => ⟨le_rfl, zero_le_one⟩, by
    simp [vstatTolerance, abs_of_nonneg htol, max_eq_left htol]⟩

-- A one-law family retains the diagonal term of the average.
example (D Q : Measure Ω) : averageCorrelation D {Q} = |pairwiseCorrelation D Q Q| := by
  classical
  simp [averageCorrelation]

-- The singleton alternative family is not tested at a level below one.
private theorem singleton_level_below_one (D Q : Measure Ω) {γ : ℝ} {d : ℝ≥0∞}
    (hD : IsProbabilityMeasure D) (hγ : 0 < γ) (hd : 0 < d) (hd₁ : d < 1)
    (hQ : IsCorrelationAlternative D Q) :
    IsAverageCorrelationLevel D {Q} γ d := by
  classical
  refine ⟨hD, hγ, hd, Finset.singleton_nonempty _, ?_, ?_⟩
  · intro R hR
    simpa only [Finset.mem_singleton.mp hR] using hQ
  · intro G hG _ hsize
    have hcard : G.card ≤ 1 := by simpa using Finset.card_le_card hG
    have hbound : d * (G.card : ℝ≥0∞) ≤ d := by
      have hcast : (G.card : ℝ≥0∞) ≤ 1 := by exact_mod_cast hcard
      simpa only [mul_one] using mul_le_mul_left' hcast d
    have hone : (1 : ℝ≥0∞) ≤ d * (G.card : ℝ≥0∞) := by simpa using hsize
    exact (not_lt_of_ge (hone.trans hbound) hd₁).elim

-- A witness remains valid when the decision problem gains alternatives.
example (D : Measure Ω) {A B : Set (Measure Ω)} {γ : ℝ} {d : ℝ≥0∞}
    (hw : HasDecisionDimensionWitness D A γ d) (hAB : A ⊆ B) :
    HasDecisionDimensionWitness D B γ d ∧
      decisionCorrelationDimension D A γ ≤ decisionCorrelationDimension D B γ :=
  ⟨hw.mono hAB, decisionCorrelationDimension_mono D hAB γ⟩

-- At mean one half and t = 16, the square-root branch gives 1/8 rather than 1/16.
example (D : Measure Ω) [IsProbabilityMeasure D] :
    VSTATReply D 16 (fun _ => 1 / 2) (5 / 8) ∧
      ¬ VSTATReply D 16 (fun _ => 1 / 2) (63 / 100) := by
  have hmean : ∫ _ : Ω, (1 / 2 : ℝ) ∂D = 1 / 2 := by simp
  have ht : vstatTolerance 16 (1 / 2) = 1 / 8 := by
    unfold vstatTolerance
    rw [show (1 / 2 : ℝ) * (1 - 1 / 2) / 16 = (1 / 8 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 8), max_eq_right (by norm_num)]
  constructor
  · refine ⟨inferInstance, by norm_num, measurable_const, fun _ => ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [hmean, ht]
    norm_num
  · rintro ⟨_, _, _, _, h⟩
    rw [hmean, ht] at h
    norm_num at h

-- An empty alternative class has no witness, even at its numerical dimension of zero.
example (D : Measure Ω) (γ : ℝ) :
    decisionCorrelationDimension D ∅ γ = 0 ∧ ∀ d, ¬ HasDecisionDimensionWitness D ∅ γ d := by
  have hnone (d : ℝ≥0∞) : ¬ HasDecisionDimensionWitness D ∅ γ d := by
    rintro ⟨H, hH, _, _, _, ⟨Q, hQ⟩, _, _⟩
    exact hH (show Q ∈ (↑H : Set (Measure Ω)) from hQ)
  refine ⟨?_, hnone⟩
  have hempty : {d | HasDecisionDimensionWitness D ∅ γ d} = ∅ :=
    Set.eq_empty_of_forall_notMem hnone
  simp [decisionCorrelationDimension, hempty]

section TwoPoint

local instance : MeasurableSpace Bool := ⊤
local instance : MeasurableSingletonClass Bool := ⟨fun _ => trivial⟩

private noncomputable def fairRef : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false)

private theorem fairRef_singleton (b : Bool) : fairRef {b} = (2 : ℝ≥0∞)⁻¹ := by
  cases b <;> simp [fairRef]

local instance : IsProbabilityMeasure fairRef := by
  constructor
  rw [show (Set.univ : Set Bool) = {true} ∪ {false} by ext b; cases b <;> simp,
    measure_union (by simp) (measurableSet_singleton _), fairRef_singleton,
    fairRef_singleton, ENNReal.inv_two_add_inv_two]

private theorem centered_point (a b : Bool) :
    centeredDensity fairRef (Measure.dirac a) b = if b = a then 1 else -1 := by
  unfold centeredDensity
  rw [Measure.rnDeriv_eq_measure_singleton_div (Measure.dirac a) fairRef (x := b)
    (by rw [fairRef_singleton]; simp) (by rw [fairRef_singleton]; simp), fairRef_singleton]
  rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
  cases a <;> cases b <;> norm_num [Set.indicator_apply, div_eq_mul_inv, ENNReal.toReal_ofNat]

private theorem point_admissible (a : Bool) :
    IsCorrelationAlternative fairRef (Measure.dirac a) := by
  refine ⟨inferInstance, ?_, ?_⟩
  · intro s hs
    have hempty : s = ∅ := by
      by_contra h
      obtain ⟨b, hb⟩ := Set.nonempty_iff_ne_empty.mpr h
      have hz := measure_mono_null (Set.singleton_subset_iff.mpr hb) hs
      rw [fairRef_singleton] at hz
      exact (by simp : (2 : ℝ≥0∞)⁻¹ ≠ 0) hz
    simp [hempty]
  · have hm : Measurable (centeredDensity fairRef (Measure.dirac a)) := fun _ _ => trivial
    refine MemLp.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun b => ?_)
    rw [centered_point]
    split <;> simp

private theorem correlation_points (a b : Bool) :
    pairwiseCorrelation fairRef (Measure.dirac a) (Measure.dirac b) = if a = b then 1 else -1 := by
  have hprod (x : Bool) :
      centeredDensity fairRef (Measure.dirac a) x * centeredDensity fairRef (Measure.dirac b) x =
        if a = b then 1 else -1 := by
    rw [centered_point, centered_point]
    cases a <;> cases b <;> cases x <;> norm_num
  unfold pairwiseCorrelation
  simp only [hprod, integral_const, probReal_univ, one_smul]

-- Opposite point masses have correlation −1, but all four absolute terms in the average are 1.
example : pairwiseCorrelation fairRef (Measure.dirac false) (Measure.dirac true) = -1 ∧
    averageCorrelation fairRef {Measure.dirac false, Measure.dirac true} = 1 := by
  classical
  have hne : (Measure.dirac false : Measure Bool) ≠ Measure.dirac true := by
    intro h
    have he := congrArg (fun Q : Measure Bool => Q {false}) h
    simp at he
  constructor
  · norm_num [correlation_points]
  · simp [averageCorrelation, correlation_points, Finset.sum_insert, hne] <;> norm_num

-- A single point mass at threshold 1/2 has supremum 1 but cannot witness level 1.
example : decisionCorrelationDimension fairRef {Measure.dirac false} (1 / 2) = 1 ∧
    ¬ HasDecisionDimensionWitness fairRef {Measure.dirac false} (1 / 2) 1 := by
  classical
  let Q : Measure Bool := Measure.dirac false
  change decisionCorrelationDimension fairRef {Q} (1 / 2) = 1 ∧
    ¬ HasDecisionDimensionWitness fairRef {Q} (1 / 2) 1
  have hbad (d : ℝ≥0∞) (hd : 1 ≤ d) :
      ¬ HasDecisionDimensionWitness fairRef {Q} (1 / 2) d := by
    rintro ⟨H, hsub, _, _, _, hne, _, hcorr⟩
    have hh : H ⊆ {Q} := by
      intro R hR
      exact Finset.mem_singleton.mpr (Set.mem_singleton_iff.mp (hsub hR))
    have he : H = {Q} := (Finset.Nonempty.subset_singleton_iff hne).mp hh
    subst H
    have hsize : (({Q} : Finset (Measure Bool)).card : ℝ≥0∞) ≤
        d * (({Q} : Finset (Measure Bool)).card : ℝ≥0∞) := by simpa using hd
    have h := hcorr {Q} (by rfl) (Finset.singleton_nonempty _) hsize
    norm_num [averageCorrelation, Q, correlation_points] at h
  refine ⟨?_, hbad 1 le_rfl⟩
  unfold decisionCorrelationDimension
  apply le_antisymm
  · exact sSup_le fun d hd => (lt_of_not_ge (fun h => hbad d h hd)).le
  · by_contra! h
    obtain ⟨d, hsd, hd⟩ := exists_between h
    have hpos : 0 < d := (zero_le _).trans_lt hsd
    have hw : HasDecisionDimensionWitness fairRef {Q} (1 / 2) d :=
      ⟨{Q}, by simp, singleton_level_below_one fairRef Q inferInstance (by norm_num)
        hpos hd (point_admissible false)⟩
    have hdSup := le_sSup (show d ∈ {e | HasDecisionDimensionWitness fairRef {Q} (1 / 2) e}
      from hw)
    exact (not_lt_of_ge hdSup) hsd

end TwoPoint

end MathlibExtTest.Probability.Statistics.StatisticalQueryDimension
