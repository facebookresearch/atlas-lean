/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.LotkaCharacteristicEquationReLtOfCharFunComplexEqOne
import Domains.Biology.Ecology.LotkaCharacteristicRoot
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Analysis.SpecialFunctions.Exp

open WantedExt.Biology.Ecology.LotkaCharacteristicEquationWanted
open Domains.Biology.Ecology.LotkaCharacteristicRoot

namespace DomainsTest.Biology.Ecology.LotkaCharacteristicEquationReLtOfCharFunComplexEqOne

open MeasureTheory Filter Topology Real

/-- A net maternity function: exponential growth on the reproductive span `[0, 1]`. -/
private noncomputable def phi : ℝ → ℝ := (Set.Icc 0 1).indicator fun a => Real.exp a

private theorem phi_mem (a : ℝ) (ha : a ∈ Set.Icc 0 1) : phi a = Real.exp a :=
  Set.indicator_of_mem ha _

private theorem phi_notMem (a : ℝ) (ha : a ∉ Set.Icc 0 1) : phi a = 0 :=
  Set.indicator_of_notMem ha _

private theorem phi_measurable : Measurable phi :=
  Real.continuous_exp.measurable.indicator measurableSet_Icc

private theorem phi_nonneg (a : ℝ) : 0 ≤ phi a := by
  by_cases ha : a ∈ Set.Icc 0 1
  · rw [phi_mem a ha]
    exact (Real.exp_pos a).le
  · exact le_of_eq (phi_notMem a ha).symm

private theorem phi_eq_zero_of_neg (a : ℝ) (ha : a < 0) : phi a = 0 := by
  apply phi_notMem
  intro hmem
  exact not_lt_of_ge (Set.mem_Icc.mp hmem).1 ha

private theorem phi_eq_zero_of_gt (a : ℝ) (ha : 1 < a) : phi a = 0 := by
  apply phi_notMem
  intro hmem
  exact not_lt_of_ge (Set.mem_Icc.mp hmem).2 ha

private theorem phi_not_ae_eq_zero : ¬ phi =ᵐ[volume] 0 := by
  intro hae
  have hsub : Set.Icc (0 : ℝ) 1 ⊆ {a | phi a ≠ 0} := by
    intro a ha
    show phi a ≠ 0
    rw [phi_mem a ha]
    exact (Real.exp_pos a).ne'
  have hvol : volume (Set.Icc (0 : ℝ) 1) = 1 := by
    simp [Real.volume_Icc]
  have h1 : (1 : ENNReal) ≤ volume {a | phi a ≠ 0} := by
    rw [← hvol]
    exact MeasureTheory.measure_mono hsub
  have h0 : volume {a | phi a ≠ 0} = 0 := by
    have h := MeasureTheory.ae_iff.mp (show ∀ᵐ a ∂volume, phi a = 0 from hae)
    simpa using h
  rw [h0] at h1
  exact one_ne_zero (le_antisymm h1 zero_le)

private theorem phi_integrable_exp (s : ℝ) :
    Integrable (fun a => Real.exp (-(s * a)) * phi a) volume := by
  have hfin : volume (Set.Icc (0 : ℝ) 1) ≠ ⊤ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have hg : Integrable
      ((Set.Icc (0 : ℝ) 1).indicator fun _ => Real.exp |s| * Real.exp 1) volume :=
    (MeasureTheory.integrableOn_const hfin).integrable_indicator measurableSet_Icc
  have hcont : Continuous (fun a : ℝ => Real.exp (-(s * a))) :=
    Real.continuous_exp.comp ((continuous_const.mul continuous_id).neg)
  have hmeas : Measurable (fun a : ℝ => Real.exp (-(s * a)) * phi a) :=
    hcont.measurable.mul phi_measurable
  refine MeasureTheory.Integrable.mono' hg hmeas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun a => ?_)
  by_cases ha : a ∈ Set.Icc (0 : ℝ) 1
  · obtain ⟨ha0, ha1⟩ := Set.mem_Icc.mp ha
    have habs : |s * a| ≤ |s| := by
      rw [abs_mul]
      have ha1' : |a| ≤ 1 := by
        rw [abs_of_nonneg ha0]
        exact ha1
      calc |s| * |a| ≤ |s| * 1 := mul_le_mul_of_nonneg_left ha1' (abs_nonneg s)
        _ = |s| := mul_one _
    have hexp : Real.exp (-(s * a)) ≤ Real.exp |s| :=
      Real.exp_le_exp.mpr (le_trans (neg_le_abs _) habs)
    have hexp1 : Real.exp a ≤ Real.exp 1 := Real.exp_le_exp.mpr ha1
    have hnn : 0 ≤ Real.exp (-(s * a)) * Real.exp a :=
      mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
    rw [phi_mem a ha, Set.indicator_of_mem ha, Real.norm_eq_abs, abs_of_nonneg hnn]
    exact mul_le_mul hexp hexp1 (Real.exp_pos _).le (Real.exp_pos _).le
  · have hf : phi a = 0 := phi_notMem a ha
    have hgi : (Set.Icc (0 : ℝ) 1).indicator (fun _ => Real.exp |s| * Real.exp 1) a = 0 :=
      Set.indicator_of_notMem ha _
    rw [hf, hgi]
    simp

private theorem hphi : IsNetMaternity phi :=
  ⟨phi_measurable, phi_nonneg, phi_eq_zero_of_neg, ⟨1, phi_eq_zero_of_gt⟩,
    phi_not_ae_eq_zero, phi_integrable_exp⟩

/-- The real root of `phi` is `1`: the exponential weights cancel on `[0, 1]`. -/
private theorem hr : charFun phi 1 = 1 := by
  have h : charFun phi 1 = ∫ a in Set.Icc (0 : ℝ) 1, Real.exp (-(1 * a)) * Real.exp a := by
    show charFun ((Set.Icc (0 : ℝ) 1).indicator fun a => Real.exp a) 1 = _
    rw [charFun_indicator _ _ measurableSet_Icc]
  rw [h]
  have heq : (∫ a in Set.Icc (0 : ℝ) 1, Real.exp (-(1 * a)) * Real.exp a)
      = ∫ a in Set.Icc (0 : ℝ) 1, 1 := by
    apply MeasureTheory.setIntegral_congr_ae measurableSet_Icc
    filter_upwards with a
    intro _
    rw [one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [heq]
  simp

/-- Every other complex root of `phi` has real part less than `1`. -/
private theorem re_lt_one_of_root {z : ℂ} (hz : charFunComplex phi z = 1)
    (hzr : z ≠ ((1 : ℝ) : ℂ)) :
    z.re < 1 :=
  re_lt_of_charFunComplex_eq_one hphi hr hz hzr

/-- A complex root of `phi` with real part at least `1` is `1` itself. -/
private theorem eq_one_of_re_ge {z : ℂ} (hz : charFunComplex phi z = 1) (hle : 1 ≤ z.re) :
    z = ((1 : ℝ) : ℂ) := by
  by_contra hne
  exact not_lt_of_ge hle (re_lt_one_of_root hz hne)

/-- The net reproduction number exceeds one, as the positive root `1` requires. -/
private theorem one_lt_integral_phi : 1 < ∫ a, phi a :=
  (sign_of_charFun_eq_one hphi hr).1.mp zero_lt_one

end DomainsTest.Biology.Ecology.LotkaCharacteristicEquationReLtOfCharFunComplexEqOne
