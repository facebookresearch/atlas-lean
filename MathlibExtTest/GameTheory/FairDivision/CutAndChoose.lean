/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.FairDivision.CutAndChoose
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.NormNum

/-!
# Tests for cut and choose

Two concrete valuations: `unif`, the length of `[0, 1]`, and `rightHalf`, twice the length of
`[1/2, 1]`. With `unif` as the cutter, the cut point is `1/2`. A `unif` chooser values `[0, 1/2]`
at exactly `1/2` and takes it; a `rightHalf` chooser values it at `0` and takes `(1/2, 1]`, so
both branches of the choice are exercised. Two empty pieces are envy-free but not proportional,
so the total-value hypothesis of `isProportional_iff_isEnvyFree_of_fin_two` cannot be dropped.

`unif`, `rightHalf` and `rightHalf_eval_zero_half` are the only public declarations: they are
shared test fixtures for other cake-cutting tests.
-/

open MeasureTheory Set
open MathlibExt.GameTheory.FairDivision.RobertsonWebb

namespace MathlibExtTest.GameTheory.FairDivision.CutAndChoose

/-- The uniform valuation: the length of the part of a set inside `[0, 1]`. -/
@[expose] public noncomputable def unif : RWValuation where
  measure := volume.restrict (Icc (0 : ℝ) 1)
  probability := ⟨by simp⟩
  supported := by
    rw [Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self, measure_empty]
  nullSingleton := inferInstance

/-- Twice the length of the part of a set inside `[1/2, 1]`. -/
@[expose] public noncomputable def rightHalf : RWValuation where
  measure := (volume.restrict (Icc (1 / 2 : ℝ) 1)).withDensity fun _ => 2
  probability := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, setLIntegral_const,
      Real.volume_Icc, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num⟩
  supported := by
    rw [withDensity_apply _ measurableSet_Icc.compl, Measure.restrict_restrict
      measurableSet_Icc.compl, setLIntegral_const]
    have h : (Icc (0 : ℝ) 1)ᶜ ∩ Icc (1 / 2) 1 = ∅ := by
      ext t
      simp only [mem_inter_iff, mem_compl_iff, mem_Icc, mem_empty_iff_false, iff_false]
      intro ⟨h1, h2, h3⟩
      exact h1 ⟨by linarith, h3⟩
    rw [h, measure_empty, mul_zero]
  nullSingleton := inferInstance

theorem unif_eval_zero {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) : unif.eval 0 z = z := by
  change (volume.restrict (Icc (0 : ℝ) 1)).real (Ioc 0 z) = z
  rw [measureReal_def, Measure.restrict_apply measurableSet_Ioc,
    inter_eq_left.mpr (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl hz.2)), Real.volume_Ioc,
    ENNReal.toReal_ofReal (by linarith [hz.1]), sub_zero]

/-- The uniform cutter cuts at `1/2`. -/
theorem unif_halfCut : unif.halfCut = 1 / 2 := by
  refine unif.isLeast_halfCut.unique ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, ?_⟩
  · exact unif_eval_zero ⟨by norm_num, by norm_num⟩
  · rintro z ⟨hz, hz'⟩
    rw [unif_eval_zero hz] at hz'
    exact hz'.ge

/-- `rightHalf` gives no value to `(0, 1/2]`. -/
public theorem rightHalf_eval_zero_half : rightHalf.eval 0 (1 / 2) = 0 := by
  change ((volume.restrict (Icc (1 / 2 : ℝ) 1)).withDensity fun _ => 2).real (Ioc 0 (1 / 2)) = 0
  rw [measureReal_def, withDensity_apply _ measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc, setLIntegral_const]
  have h : Ioc (0 : ℝ) (1 / 2) ∩ Icc (1 / 2) 1 = {1 / 2} := by
    ext t
    simp only [mem_inter_iff, mem_Ioc, mem_Icc, mem_singleton_iff]
    constructor
    · rintro ⟨⟨-, h1⟩, h2, -⟩
      exact le_antisymm h1 h2
    · rintro rfl
      norm_num
  rw [h, Real.volume_singleton, mul_zero, ENNReal.toReal_zero]

/-- Equal preferences: the chooser values `[0, 1/2]` at exactly `1/2` and takes it. -/
theorem cutAndChoose_unif_unif : cutAndChoose ![unif, unif] = ![Ioc (1 / 2) 1, Icc 0 (1 / 2)] := by
  have hv : unif.eval 0 (1 / 2) = 1 / 2 := unif_eval_zero ⟨by norm_num, by norm_num⟩
  simp only [cutAndChoose, cutAndChooseOfAnswers, Matrix.cons_val_zero, Matrix.cons_val_one,
    unif_halfCut, hv, le_refl, ite_true]

/-- A chooser who wants only `[1/2, 1]` values `[0, 1/2]` at `0` and takes `(1/2, 1]`. -/
theorem cutAndChoose_unif_rightHalf :
    cutAndChoose ![unif, rightHalf] = ![Icc 0 (1 / 2), Ioc (1 / 2) 1] := by
  have hv : ¬ (1 / 2 : ℝ) ≤ rightHalf.eval 0 (1 / 2) := by
    rw [rightHalf_eval_zero_half]
    norm_num
  simp only [cutAndChoose, cutAndChooseOfAnswers, Matrix.cons_val_zero, Matrix.cons_val_one,
    unif_halfCut, hv, ite_false]

/-- The cut-and-choose allocation of the last example: each agent values its own piece at
`1/2` and `1`. -/
theorem cutAndChoose_unif_rightHalf_values :
    unif.measure.real (Icc 0 (1 / 2)) = 1 / 2 ∧ rightHalf.measure.real (Ioc (1 / 2) 1) = 1 := by
  refine ⟨?_, ?_⟩
  · rw [unif.measureReal_Icc, unif_eval_zero ⟨by norm_num, by norm_num⟩]
  · have h := rightHalf.eval_add_eval (x := 0) (y := 1 / 2) (z := 1) (by norm_num) (by norm_num)
    rw [rightHalf_eval_zero_half, rightHalf.eval_zero_one, zero_add] at h
    exact h

/-- Two empty pieces are envy-free. -/
theorem isEnvyFree_empty (V : Fin 2 → RWValuation) : IsEnvyFree V fun _ => ∅ := by
  intro i j
  exact le_rfl

/-- Two empty pieces are not proportional: the total-value hypothesis of
`isProportional_iff_isEnvyFree_of_fin_two` is needed. -/
theorem not_isProportional_empty (V : Fin 2 → RWValuation) : ¬ IsProportional V fun _ => ∅ := by
  intro h
  have h0 := h 0
  simp only [Fintype.card_fin, measureReal_empty] at h0
  norm_num at h0

end MathlibExtTest.GameTheory.FairDivision.CutAndChoose
