/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.RandomPreyDiseaseAttractor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.MeasureTheory.Group.AddCircle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Regression checks with unequal conversion and mortality rates. -/

open MeasureTheory Set
open scoped NNReal ENNReal

namespace DomainsTest.Biology.Ecology.RandomPreyDisease

open Domains.Biology.Ecology.RandomPreyDisease

private noncomputable def p : Rates :=
  ⟨1, 1 / 4, 2, 3, 2, 4, 7, 1 / 144, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private noncomputable def band : RecruitmentRange :=
  ⟨2, 1 / 2, by norm_num, by norm_num, by norm_num⟩

private def f : State → ℝ := Prod.fst
private def g : State → ℝ := fun x => x.2.2

example : field p f g 3 (2, 3, 4) = (-17 / 2, -63 / 2, 755 / 9) := by
  norm_num [field, p, f, g]

example : siField p 3 (2, 3) = (-1 / 2, -15 / 2) := by
  norm_num [siField, p]

example : mass p 2 (3, 2, 1) = 15 ∧ mass p 4 (3, 2, 1) = 21 := by
  norm_num [p, mass]

example : lower band = 1 ∧ upper band = 3 ∧ upperMass p band = 12 ∧
    lowerMass p band 0 = 1 / 7 ∧ lowerMass p band 12 = 0 := by
  norm_num [lower, upper, upperMass, lowerMass, band, p, min_def, max_def]

-- The loss rate in the mass bound can be the predator mortality, not always μ;
-- the susceptible weight can be γ, not always the infected conversion rate.
private noncomputable def alternateRates : Rates := { p with
  gamma := 6
  gamma_pos := by norm_num
  delta1 := 1 / 2
  delta1_pos := by norm_num
}

example : upperMass alternateRates band = 36 := by
  norm_num [alternateRates, upperMass, upper, band, p, min_def, max_def]

example : (3, 0, 0) ∈ region p band 0 ∧ (3, 0, 1) ∉ region p band 0 ∧
    (0, 0, 0) ∉ region p band 0 := by
  norm_num [region, viable, mass, lowerMass, upperMass, lower, upper, band, p, min_def, max_def]

example : (3, 1 / 6) ∈ siRegion p band (1 / 6) ∧
    (3, 1 / 5) ∉ siRegion p band (1 / 6) := by
  norm_num [siRegion, lower, upper, band, p]

private noncomputable def response : Responses where
  f := f
  g := g
  local_f _ _ := ⟨univ, Filter.univ_mem, 1, LipschitzWith.prod_fst.lipschitzOnWith⟩
  local_g _ _ := by
    have h₁ : LipschitzWith 1 (Prod.snd : State → ℝ × ℝ) := LipschitzWith.prod_snd
    have h₂ : LipschitzWith 1 (Prod.snd : ℝ × ℝ → ℝ) := LipschitzWith.prod_snd
    have h : LipschitzWith 1 ((Prod.snd : ℝ × ℝ → ℝ) ∘ (Prod.snd : State → ℝ × ℝ)) := by
      simpa only [one_mul] using h₂.comp h₁
    refine ⟨univ, Filter.univ_mem, 1, ?_⟩
    exact h.lipschitzOnWith
  f_nonneg _ h := h.1
  g_nonneg _ h := h.2.2
  f_s _ h := h
  f_i _ _ := le_rfl
  f_p _ _ := le_rfl
  g_s _ _ := le_rfl
  g_i _ _ := le_rfl
  g_p _ h := h
  f_zero _ _ _ _ := rfl
  g_zero _ _ _ _ := rfl
  f_pos _ h := h

example : extinctionRate p response 3 = 1 ∧ extinctionRate p response 2 = 5 / 2 ∧
    extinctionRate p response (7 / 2) = 0 := by
  norm_num [extinctionRate, p, response, f, min_def]

example : (field p response.f response.g 3 (2, 3, 0)).2.2 = 0 := by
  norm_num [field, p, response, f, g]

-- The flow may have no variation at all; a nonzero allowed amplitude is only a bound.
private noncomputable def θ : NoiseFlow Unit where
  law := Measure.dirac ()
  probability := inferInstance
  shift _ := id
  measurable_shift := measurable_snd
  shift_zero _ := rfl
  shift_add _ _ _ := rfl
  preserving _ := MeasurePreserving.id _

private noncomputable def recruitment : BoundedRecruitment θ where
  band := band
  recruitment _ := 3
  measurable_recruitment := measurable_const
  range _ := by norm_num [band, lower, upper]
  continuous_path _ := continuous_const

example : susceptibleEquilibrium recruitment p () = 3 := by
  rw [susceptibleEquilibrium_constant recruitment p () 3 (fun _ => rfl)]
  norm_num [p]

-- Uniform phase translates by the elapsed time modulo 2π.
private abbrev Phase := AddCircle (2 * Real.pi)

private instance : Fact (0 < 2 * Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩

private noncomputable def phaseLaw : Measure Phase :=
  (ENNReal.ofReal (2 * Real.pi))⁻¹ • volume

private noncomputable def phaseFlow : NoiseFlow Phase where
  law := phaseLaw
  probability := ⟨by
    unfold phaseLaw
    rw [smul_apply, AddCircle.measure_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by simp [Real.pi_pos]) ENNReal.ofReal_ne_top⟩
  shift t a := (t : Phase) + a
  measurable_shift := by
    have hc : Continuous (fun t : ℝ => (t : Phase)) := Real.Angle.continuous_coe
    exact ((hc.comp continuous_fst).add continuous_snd).measurable
  shift_zero a := by rw [AddCircle.coe_zero, zero_add]
  shift_add t s a := by rw [AddCircle.coe_add, add_assoc]
  preserving t :=
    (measurePreserving_add_left (volume : Measure Phase) (t : Phase)).smul_measure _

private noncomputable def phaseRecruitment : BoundedRecruitment phaseFlow where
  band := band
  recruitment a := 2 + Real.Angle.sin a
  measurable_recruitment := by
    have hc : Continuous (fun a : Phase => Real.Angle.sin a) := Real.Angle.continuous_sin
    exact (continuous_const.add hc).measurable
  range a := by
    induction a using Real.Angle.induction_on with
    | h x =>
      have hlo := Real.neg_one_le_sin x
      have hhi := Real.sin_le_one x
      norm_num [band, lower, upper, Real.Angle.sin_coe]
      exact ⟨by linarith, by linarith⟩
  continuous_path a := by
    have hc : Continuous (fun t : ℝ => (t : Phase)) := Real.Angle.continuous_coe
    have hs : Continuous (fun a : Phase => Real.Angle.sin a) := Real.Angle.continuous_sin
    exact continuous_const.add (hs.comp (hc.add continuous_const))

private theorem phaseHistory (s : ℝ) : phaseRecruitment.recruitment (phaseFlow.shift s 0) =
    2 + Real.sin s := by
  have h : phaseFlow.shift s (0 : Phase) = (s : Phase) :=
    add_zero (s : Phase)
  rw [h]
  change 2 + Real.Angle.sin (s : Real.Angle) = 2 + Real.sin s
  rw [Real.Angle.sin_coe]

-- At phase zero the current recruitment is 2, but the pullback equilibrium is 3/2.
example : susceptibleEquilibrium phaseRecruitment p 0 = 3 / 2 ∧
    phaseRecruitment.recruitment 0 / p.mu = 2 := by
  constructor
  · have hi := (susceptibleEquilibrium_bounds phaseRecruitment p 0).1
    simp only [phaseHistory, p, one_mul] at hi
    let primitive := fun s : ℝ => Real.exp s * (2 + (Real.sin s - Real.cos s) / 2)
    have hd (s : ℝ) : HasDerivAt primitive ((2 + Real.sin s) * Real.exp s) s := by
      have h := (Real.hasDerivAt_exp s).fun_mul
        ((((Real.hasDerivAt_sin s).fun_sub (Real.hasDerivAt_cos s)).div_const 2).const_add 2)
      convert h using 1
      ring
    have hb : Filter.Tendsto primitive Filter.atBot (nhds 0) := by
      apply squeeze_zero_norm' (a := fun s => Real.exp s * 3)
      · exact Filter.Eventually.of_forall fun s => by
          have hs₁ := Real.neg_one_le_sin s
          have hs₂ := Real.sin_le_one s
          have hc₁ := Real.neg_one_le_cos s
          have hc₂ := Real.cos_le_one s
          have h : |2 + (Real.sin s - Real.cos s) / 2| ≤ 3 :=
            abs_le.mpr ⟨by linarith, by linarith⟩
          rw [Real.norm_eq_abs, show primitive s = _ from rfl, abs_mul,
            abs_of_nonneg (Real.exp_pos s).le]
          exact mul_le_mul_of_nonneg_left h (Real.exp_pos s).le
      · simpa only [zero_mul] using Real.tendsto_exp_atBot.mul_const (3 : ℝ)
    unfold susceptibleEquilibrium
    simp only [phaseHistory, p, one_mul]
    rw [integral_Iic_of_hasDerivAt_of_tendsto' (fun s _ => hd s) hi hb]
    norm_num [primitive]
  · change (2 + Real.Angle.sin 0) / 1 = (2 : ℝ)
    simp

end DomainsTest.Biology.Ecology.RandomPreyDisease
