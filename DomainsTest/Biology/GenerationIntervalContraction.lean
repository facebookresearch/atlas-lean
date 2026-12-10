/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.GenerationIntervalContraction
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.UniformOn

/-!
# Tests for mean generation interval contraction

Concrete two-point instances exercising
`Domains.Biology.GenerationIntervalContraction.mean_generationInterval_le_mean_contactInterval`:
the strict contraction inequality with contact intervals `1` and `2`, the
constant-interval equality case, and the no-competition (`S = 1`) equality case.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace DomainsTest.Biology.GenerationIntervalContraction

/-- Contact intervals `1, 2` on the two-point space. -/
private def testτ : Fin 2 → ℝ≥0∞ :=
  fun i => ENNReal.ofReal (if i = 0 then (1 : ℝ) else 2)

/-- Constant contact interval `1` on the two-point space. -/
private def testτconst : Fin 2 → ℝ≥0∞ := fun _ => ENNReal.ofReal 1

/-- Escape probability dropping from `1` to `0` after time `1`. -/
private noncomputable def testS : ℝ → ℝ :=
  Set.indicator (Set.Iic (1 : ℝ)) (fun _ => (1 : ℝ))

/-- Constant escape probability `1 / 2`. -/
private noncomputable def testShalf : ℝ → ℝ := fun _ => 1 / 2

/-- Constant escape probability `1` (no competition). -/
private def testSone : ℝ → ℝ := fun _ => 1

private theorem testτ_zero : (testτ 0).toReal = 1 := by
  unfold testτ
  split_ifs with h
  · exact ENNReal.toReal_ofReal zero_le_one
  · exact absurd rfl h

private theorem testτ_one : (testτ 1).toReal = 2 := by
  unfold testτ
  split_ifs with h
  · exact absurd h (by decide)
  · exact ENNReal.toReal_ofReal (show (0 : ℝ) ≤ 2 by norm_num)

private theorem testτconst_toReal (i : Fin 2) : (testτconst i).toReal = 1 := by
  simp only [testτconst, ENNReal.toReal_ofReal zero_le_one]

private theorem testτ_abs_le (i : Fin 2) : ‖(testτ i).toReal‖ ≤ 2 := by
  simp only [testτ]
  split_ifs
  · rw [ENNReal.toReal_ofReal zero_le_one, Real.norm_eq_abs]
    norm_num
  · rw [ENNReal.toReal_ofReal (show (0 : ℝ) ≤ 2 by norm_num), Real.norm_eq_abs]
    norm_num

private theorem testτconst_abs_le (i : Fin 2) : ‖(testτconst i).toReal‖ ≤ 1 := by
  rw [testτconst_toReal, Real.norm_eq_abs]
  norm_num

private theorem testτ_finite : {ω : Fin 2 | testτ ω < ∞} = Set.univ := by
  ext i
  simp [testτ]

private theorem testτconst_finite : {ω : Fin 2 | testτconst ω < ∞} = Set.univ := by
  ext i
  simp [testτconst]

/-- Strict contraction on a two-point space: contact intervals `1` and `2` with
escape probability dropping from `1` to `0` after time `1`, and transmission
exactly at the early contact. The observed mean is `1`, the intrinsic mean is
`3 / 2`. -/
theorem test_contraction_twoPoint :
    (∫ ω, (testτ ω).toReal ∂(uniformOn Set.univ)[|({0} : Set (Fin 2))])
        ≤ ∫ ω, (testτ ω).toReal ∂(uniformOn Set.univ)[|{ω | testτ ω < ∞}]
      ∧ (∫ ω, (testτ ω).toReal ∂(uniformOn Set.univ)[|({0} : Set (Fin 2))]) = 1
      ∧ (∫ ω, (testτ ω).toReal ∂(uniformOn Set.univ)[|{ω | testτ ω < ∞}]) = 3 / 2
      ∧ (∫ ω, (testτ ω).toReal ∂(uniformOn Set.univ)[|({0} : Set (Fin 2))])
        < ∫ ω, (testτ ω).toReal ∂(uniformOn Set.univ)[|{ω | testτ ω < ∞}] := by
  have hτ : Measurable testτ := Measurable.of_discrete
  have hX : Measurable (fun ω => (testτ ω).toReal) := hτ.ennreal_toReal
  have hτpos : ∀ᵐ ω ∂(uniformOn (Set.univ : Set (Fin 2))), 0 < testτ ω := by
    refine ae_of_all _ fun i => ?_
    simp only [testτ, ENNReal.ofReal_pos]
    split_ifs <;> norm_num
  have htrans : MeasurableSet ({0} : Set (Fin 2)) := MeasurableSet.of_discrete
  have hfin : ({0} : Set (Fin 2)) ⊆ {ω | testτ ω < ∞} := by
    intro i hi
    simp only [Set.mem_singleton_iff] at hi
    subst hi
    simp [testτ]
  have hcfin : 0 < (uniformOn (Set.univ : Set (Fin 2))) {ω | testτ ω < ∞} := by
    rw [testτ_finite, uniformOn_self Set.finite_univ Set.univ_nonempty]
    exact zero_lt_one
  have hct : 0 < (uniformOn (Set.univ : Set (Fin 2))) ({0} : Set (Fin 2)) := by
    rw [uniformOn_univ, Measure.count_singleton, Fintype.card_fin]
    exact ENNReal.div_pos one_ne_zero (ENNReal.natCast_ne_top 2)
  have hG : ∀ᵐ ω ∂(uniformOn Set.univ).restrict ({0} : Set (Fin 2)),
      (fun ω => (testτ ω).toReal) ω = (testτ ω).toReal :=
    ae_of_all _ fun _ => rfl
  have hS : Measurable testS :=
    measurable_const.indicator measurableSet_Iic
  have hSr : ∀ x, 0 ≤ testS x ∧ testS x ≤ 1 := by
    intro x
    by_cases hx : x ∈ Set.Iic (1 : ℝ) <;> simp [testS, hx]
  have hSanti : AntitoneOn testS (Set.Ioi 0) := by
    intro x _ y _ hxy
    by_cases hy : y ∈ Set.Iic (1 : ℝ)
    · have hx : x ∈ Set.Iic (1 : ℝ) := Set.mem_Iic.mpr (hxy.trans (Set.mem_Iic.mp hy))
      simp [testS, hx, hy]
    · have hle : testS y = 0 := by simp [testS, hy]
      rw [hle]
      exact (hSr x).1
  have hW : (fun x => ENNReal.ofReal (testS x))
      = (Set.Iic (1 : ℝ)).indicator 1 := by
    funext x
    by_cases hx : x ∈ Set.Iic (1 : ℝ) <;> simp [testS, hx]
  have hteq : ({0} : Set (Fin 2))
      = (fun ω => (testτ ω).toReal) ⁻¹' (Set.Iic (1 : ℝ)) ∩ {ω | testτ ω < ∞} := by
    symm
    rw [Set.eq_singleton_iff_unique_mem]
    constructor
    · refine ⟨?_, ?_⟩
      · change (testτ 0).toReal ∈ Set.Iic (1 : ℝ)
        rw [testτ_zero]
        exact Set.mem_Iic.mpr le_rfl
      · change testτ 0 < ∞
        simp [testτ]
    · intro x hx
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq] at hx
      by_cases hx0 : x = 0
      · exact hx0
      · have h2 : (testτ x).toReal = 2 := by
          unfold testτ
          split_ifs with h
          · exact absurd h hx0
          · exact ENNReal.toReal_ofReal (show (0:ℝ) ≤ 2 by norm_num)
        rw [h2, Set.mem_Iic] at hx
        exact absurd hx.1 (by norm_num)
  have hsel : Measure.map (fun ω => (testτ ω).toReal)
        ((uniformOn Set.univ).restrict ({0} : Set (Fin 2)))
      = (Measure.map (fun ω => (testτ ω).toReal)
          ((uniformOn Set.univ).restrict {ω | testτ ω < ∞})).withDensity
        (fun x => ENNReal.ofReal (testS x)) := by
    rw [hW, withDensity_indicator_one measurableSet_Iic,
      Measure.restrict_map hX measurableSet_Iic,
      Measure.restrict_restrict (hX measurableSet_Iic), hteq]
  have hPs : IsProbabilityMeasure ((uniformOn Set.univ)[|{ω | testτ ω < ∞}]) :=
    cond_isProbabilityMeasure (ne_of_gt hcfin)
  have hPt : IsProbabilityMeasure ((uniformOn Set.univ)[|({0} : Set (Fin 2))]) :=
    cond_isProbabilityMeasure (ne_of_gt hct)
  have hcM : Integrable (fun ω => (testτ ω).toReal)
      ((uniformOn Set.univ)[|{ω | testτ ω < ∞}]) :=
    Integrable.of_bound hX.aestronglyMeasurable 2 (ae_of_all _ testτ_abs_le)
  have hgM : Integrable (fun ω => (testτ ω).toReal)
      ((uniformOn Set.univ)[|({0} : Set (Fin 2))]) :=
    Integrable.of_bound hX.aestronglyMeasurable 2 (ae_of_all _ testτ_abs_le)
  have hmain := Domains.Biology.GenerationIntervalContraction.mean_generationInterval_le_mean_contactInterval
    (uniformOn (Set.univ : Set (Fin 2))) testτ (fun ω => (testτ ω).toReal)
    ({0} : Set (Fin 2)) testS hτ hτpos htrans hfin hcfin hct hG hS hSr hSanti hsel hcM hgM
  have ecount : Measure.count (Set.univ : Set (Fin 2)) = 2 := by
    rw [← Finset.coe_univ, Measure.count_apply_finset]
    simp [Finset.card_univ, Fintype.card_fin]
  have e1 : (∫ ω, (testτ ω).toReal ∂(uniformOn Set.univ)[|({0} : Set (Fin 2))]) = 1 := by
    have hsmul : ((uniformOn (Set.univ : Set (Fin 2)))[|({0} : Set (Fin 2))]) =
        ((((uniformOn (Set.univ : Set (Fin 2))) {0})⁻¹ •
          (uniformOn (Set.univ : Set (Fin 2))).restrict {0})) := rfl
    have hrint : (∫ ω, (testτ ω).toReal ∂(uniformOn (Set.univ : Set (Fin 2))).restrict {0})
        = (((uniformOn (Set.univ : Set (Fin 2))) ({0} : Set (Fin 2))).toReal) * (testτ 0).toReal := by
      rw [integral_singleton, Measure.real_def, smul_eq_mul]
    have hside : (((uniformOn (Set.univ : Set (Fin 2))) ({0} : Set (Fin 2))).toReal) ≠ 0 :=
      ne_of_gt (ENNReal.toReal_pos (ne_of_gt hct) (measure_ne_top _ _))
    rw [hsmul, integral_smul_measure, hrint, testτ_zero, smul_eq_mul, mul_one,
      ENNReal.toReal_inv]
    exact inv_mul_cancel₀ hside
  have e2 : (∫ ω, (testτ ω).toReal ∂(uniformOn Set.univ)[|{ω | testτ ω < ∞}])
      = 3 / 2 := by
    rw [testτ_finite, cond_univ]
    have hsmul : (uniformOn (Set.univ : Set (Fin 2))) =
        ((Measure.count Set.univ)⁻¹ • Measure.count.restrict Set.univ) := rfl
    rw [hsmul, integral_smul_measure, Measure.restrict_univ, ecount]
    rw [integral_count, Fin.sum_univ_two, testτ_zero, testτ_one]
    have h2r : ((2 : ℝ≥0∞)).toReal = (2 : ℝ) := by simp
    rw [ENNReal.toReal_inv, h2r, smul_eq_mul]
    norm_num
  refine ⟨hmain.1, e1, e2, ?_⟩
  rw [e1, e2]
  norm_num

/-- The constant-interval equality case on a two-point space: contact interval
`1` everywhere, constant escape probability `1 / 2`, transmission at one point
(so the transmission mass is exactly half the total mass). -/
theorem test_constCase_twoPoint :
    (∫ ω, (testτconst ω).toReal ∂(uniformOn Set.univ)[|({0} : Set (Fin 2))])
      = ∫ ω, (testτconst ω).toReal ∂(uniformOn Set.univ)[|{ω | testτconst ω < ∞}] := by
  have hτ : Measurable testτconst := Measurable.of_discrete
  have hX : Measurable (fun ω => (testτconst ω).toReal) := hτ.ennreal_toReal
  have hτpos : ∀ᵐ ω ∂(uniformOn (Set.univ : Set (Fin 2))), 0 < testτconst ω := by
    refine ae_of_all _ fun i => ?_
    simp only [testτconst, ENNReal.ofReal_pos]
    exact zero_lt_one
  have htrans : MeasurableSet ({0} : Set (Fin 2)) := MeasurableSet.of_discrete
  have hfin : ({0} : Set (Fin 2)) ⊆ {ω | testτconst ω < ∞} := by
    intro i hi
    simp only [Set.mem_singleton_iff] at hi
    subst hi
    simp [testτconst]
  have hcfin : 0 < (uniformOn (Set.univ : Set (Fin 2))) {ω | testτconst ω < ∞} := by
    rw [testτconst_finite, uniformOn_self Set.finite_univ Set.univ_nonempty]
    exact zero_lt_one
  have hμ0 : (uniformOn (Set.univ : Set (Fin 2))) ({0} : Set (Fin 2))
      = 1 / ((2 : ℕ) : ℝ≥0∞) := by
    rw [uniformOn_univ, Measure.count_singleton, Fintype.card_fin]
  have hct : 0 < (uniformOn (Set.univ : Set (Fin 2))) ({0} : Set (Fin 2)) := by
    rw [hμ0]
    exact ENNReal.div_pos one_ne_zero (ENNReal.natCast_ne_top 2)
  have hG : ∀ᵐ ω ∂(uniformOn Set.univ).restrict ({0} : Set (Fin 2)),
      (fun ω => (testτconst ω).toReal) ω = (testτconst ω).toReal :=
    ae_of_all _ fun _ => rfl
  have hS : Measurable testShalf := measurable_const
  have hSr : ∀ x, 0 ≤ testShalf x ∧ testShalf x ≤ 1 := by
    intro x
    change (0:ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1
    norm_num
  have hSanti : AntitoneOn testShalf (Set.Ioi 0) := by
    intro x _ y _ _
    change (1 / 2 : ℝ) ≤ 1 / 2
    norm_num
  have hXconst : (fun ω => (testτconst ω).toReal) = (fun _ => (1 : ℝ)) :=
    funext testτconst_toReal
  have hofhalf : ENNReal.ofReal (1 / 2 : ℝ) = 1 / ((2 : ℕ) : ℝ≥0∞) := by simp
  have hsel : Measure.map (fun ω => (testτconst ω).toReal)
        ((uniformOn Set.univ).restrict ({0} : Set (Fin 2)))
      = (Measure.map (fun ω => (testτconst ω).toReal)
          ((uniformOn Set.univ).restrict {ω | testτconst ω < ∞})).withDensity
        (fun x => ENNReal.ofReal (testShalf x)) := by
    simp only [testShalf]
    rw [hXconst, Measure.map_const, Measure.map_const, Measure.restrict_apply_univ,
      Measure.restrict_apply_univ, testτconst_finite,
      uniformOn_self Set.finite_univ Set.univ_nonempty, one_smul,
      withDensity_const, hμ0, hofhalf]
  have hPs : IsProbabilityMeasure ((uniformOn Set.univ)[|{ω | testτconst ω < ∞}]) :=
    cond_isProbabilityMeasure (ne_of_gt hcfin)
  have hPt : IsProbabilityMeasure ((uniformOn Set.univ)[|({0} : Set (Fin 2))]) :=
    cond_isProbabilityMeasure (ne_of_gt hct)
  have hcM : Integrable (fun ω => (testτconst ω).toReal)
      ((uniformOn Set.univ)[|{ω | testτconst ω < ∞}]) :=
    Integrable.of_bound hX.aestronglyMeasurable 1 (ae_of_all _ testτconst_abs_le)
  have hgM : Integrable (fun ω => (testτconst ω).toReal)
      ((uniformOn Set.univ)[|({0} : Set (Fin 2))]) :=
    Integrable.of_bound hX.aestronglyMeasurable 1 (ae_of_all _ testτconst_abs_le)
  have hmain := Domains.Biology.GenerationIntervalContraction.mean_generationInterval_le_mean_contactInterval
    (uniformOn (Set.univ : Set (Fin 2))) testτconst (fun ω => (testτconst ω).toReal)
    ({0} : Set (Fin 2)) testShalf hτ hτpos htrans hfin hcfin hct hG hS hSr hSanti hsel hcM hgM
  exact hmain.2.1 ⟨1, ae_of_all _ testτconst_toReal⟩

/-- The no-competition equality case on a two-point space: contact intervals `1`
and `2` with escape probability constantly `1`, transmission everywhere. -/
theorem test_noCompetition_twoPoint :
    (∫ ω, (testτ ω).toReal ∂(uniformOn Set.univ)[|(Set.univ : Set (Fin 2))])
      = ∫ ω, (testτ ω).toReal ∂(uniformOn Set.univ)[|{ω | testτ ω < ∞}] := by
  have hτ : Measurable testτ := Measurable.of_discrete
  have hX : Measurable (fun ω => (testτ ω).toReal) := hτ.ennreal_toReal
  have hτpos : ∀ᵐ ω ∂(uniformOn (Set.univ : Set (Fin 2))), 0 < testτ ω := by
    refine ae_of_all _ fun i => ?_
    simp only [testτ, ENNReal.ofReal_pos]
    split_ifs <;> norm_num
  have htrans : MeasurableSet (Set.univ : Set (Fin 2)) := MeasurableSet.of_discrete
  have hfin : (Set.univ : Set (Fin 2)) ⊆ {ω | testτ ω < ∞} := by
    rw [testτ_finite]
  have hcfin : 0 < (uniformOn (Set.univ : Set (Fin 2))) {ω | testτ ω < ∞} := by
    rw [testτ_finite, uniformOn_self Set.finite_univ Set.univ_nonempty]
    exact zero_lt_one
  have hct : 0 < (uniformOn (Set.univ : Set (Fin 2))) (Set.univ : Set (Fin 2)) := by
    rw [uniformOn_self Set.finite_univ Set.univ_nonempty]
    exact zero_lt_one
  have hG : ∀ᵐ ω ∂(uniformOn Set.univ).restrict (Set.univ : Set (Fin 2)),
      (fun ω => (testτ ω).toReal) ω = (testτ ω).toReal :=
    ae_of_all _ fun _ => rfl
  have hS : Measurable testSone := measurable_const
  have hSr : ∀ x, 0 ≤ testSone x ∧ testSone x ≤ 1 := by
    intro x
    simp [testSone]
  have hSanti : AntitoneOn testSone (Set.Ioi 0) := by
    intro x _ y _ _
    simp [testSone]
  have hsel : Measure.map (fun ω => (testτ ω).toReal)
        ((uniformOn Set.univ).restrict (Set.univ : Set (Fin 2)))
      = (Measure.map (fun ω => (testτ ω).toReal)
          ((uniformOn Set.univ).restrict {ω | testτ ω < ∞})).withDensity
        (fun x => ENNReal.ofReal (testSone x)) := by
    have h1 : (fun x => ENNReal.ofReal (testSone x)) = 1 := by
      funext x
      change ENNReal.ofReal (1:ℝ) = 1
      exact ENNReal.ofReal_one
    rw [h1, withDensity_one, Measure.restrict_univ, testτ_finite, Measure.restrict_univ]
  have hPs : IsProbabilityMeasure ((uniformOn Set.univ)[|{ω | testτ ω < ∞}]) :=
    cond_isProbabilityMeasure (ne_of_gt hcfin)
  have hPt : IsProbabilityMeasure ((uniformOn Set.univ)[|(Set.univ : Set (Fin 2))]) :=
    cond_isProbabilityMeasure (ne_of_gt hct)
  have hcM : Integrable (fun ω => (testτ ω).toReal)
      ((uniformOn Set.univ)[|{ω | testτ ω < ∞}]) :=
    Integrable.of_bound hX.aestronglyMeasurable 2 (ae_of_all _ testτ_abs_le)
  have hgM : Integrable (fun ω => (testτ ω).toReal)
      ((uniformOn Set.univ)[|(Set.univ : Set (Fin 2))]) :=
    Integrable.of_bound hX.aestronglyMeasurable 2 (ae_of_all _ testτ_abs_le)
  have hmain := Domains.Biology.GenerationIntervalContraction.mean_generationInterval_le_mean_contactInterval
    (uniformOn (Set.univ : Set (Fin 2))) testτ (fun ω => (testτ ω).toReal)
    (Set.univ : Set (Fin 2)) testSone hτ hτpos htrans hfin hcfin hct hG hS hSr hSanti hsel hcM hgM
  exact hmain.2.2 (ae_of_all _ fun _ => rfl)

end DomainsTest.Biology.GenerationIntervalContraction
