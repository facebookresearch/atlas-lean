/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.LotkaCharacteristicRoot
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open WantedExt.Biology.Ecology.LotkaCharacteristicEquationWanted

namespace DomainsTest.Biology.Ecology.LotkaCharacteristicRoot

open Filter MeasureTheory Real Set

-- The exponential weight cancels at rate 1, not at rate 0.
private noncomputable def maternity : ℝ → ℝ := (Icc 1 2).indicator exp

private theorem tilt_integrable (r : ℝ) :
    IntegrableOn (fun a : ℝ => exp (-(r * a)) * exp a) (Icc 1 2) :=
  (((continuous_const.mul continuous_id).neg.rexp).mul continuous_exp).integrableOn_Icc

private theorem maternity_isNetMaternity : IsNetMaternity maternity := by
  apply IsNetMaternity.mk (continuous_exp.measurable.indicator measurableSet_Icc)
  · intro a
    by_cases ha : a ∈ Icc (1 : ℝ) 2 <;> simp [ha, (exp_pos a).le]
  · intro a ha
    have hn : a ∉ Icc (1 : ℝ) 2 := fun h => (not_le_of_gt (by linarith : a < 1)) h.1
    simp [hn]
  · refine ⟨2, fun a ha => ?_⟩
    have hn : a ∉ Icc (1 : ℝ) 2 := fun h => (not_le_of_gt ha) h.2
    simp [hn]
  · intro h
    rw [Filter.EventuallyEq, ae_iff] at h
    change volume {a : ℝ | maternity a ≠ 0} = 0 at h
    have hz : volume (Icc (1 : ℝ) 2) = 0 := measure_mono_null (fun a ha => by
      change maternity a ≠ 0
      simp [maternity, ha]) h
    norm_num [Real.volume_Icc] at hz
  · intro r
    refine ((tilt_integrable r).integrable_indicator measurableSet_Icc).congr
      (ae_of_all volume fun a => ?_)
    by_cases ha : a ∈ Icc (1 : ℝ) 2 <;> simp [ha]

private theorem integral_const_Icc (c : ℝ) : (∫ _ in Icc (1 : ℝ) 2, c) = c := by
  norm_num [setIntegral_const, Real.volume_real_Icc]

-- Independent computation of the root: the integrand is 1 on the unit-length interval.
private theorem charFun_maternity_one : charFun maternity 1 = 1 := by
  rw [maternity, charFun_indicator _ _ measurableSet_Icc]
  calc
    _ = ∫ _ in Icc (1 : ℝ) 2, (1 : ℝ) := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro a _
      change exp (-(1 * a)) * exp a = 1
      rw [one_mul, ← exp_add, neg_add_cancel, exp_zero]
    _ = 1 := integral_const_Icc 1

-- Independently rule out other roots by bounding the tilted density on the whole interval.
example (r : ℝ) : charFun maternity r = 1 ↔ r = 1 := by
  refine ⟨fun hr => ?_, fun hr => hr ▸ charFun_maternity_one⟩
  rw [maternity, charFun_indicator _ _ measurableSet_Icc] at hr
  have hc : IntegrableOn (fun _ : ℝ => exp (1 - r)) (Icc 1 2) :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  rcases lt_trichotomy r 1 with hlt | heq | hgt
  · have hle := setIntegral_mono_on hc (tilt_integrable r) measurableSet_Icc (fun a ha => by
      rw [← exp_add]
      apply Real.exp_le_exp.mpr
      have h := mul_nonneg (sub_nonneg.mpr hlt.le) (sub_nonneg.mpr ha.1)
      linarith)
    rw [integral_const_Icc, hr] at hle
    exact ((Real.one_lt_exp_iff.mpr (sub_pos.mpr hlt)).not_ge hle).elim
  · exact heq
  · have hle := setIntegral_mono_on (tilt_integrable r) hc measurableSet_Icc (fun a ha => by
      rw [← exp_add]
      apply Real.exp_le_exp.mpr
      have h := mul_nonneg (sub_nonneg.mpr hgt.le) (sub_nonneg.mpr ha.1)
      linarith)
    rw [integral_const_Icc, hr] at hle
    exact ((Real.exp_lt_one_iff.mpr (sub_neg.mpr hgt)).not_ge hle).elim

-- Client of the public uniqueness theorem at the independently computed root.
example (r : ℝ) (hr : charFun maternity r = 1) : r = 1 := by
  obtain ⟨s, _, hs⟩ := existsUnique_charFun_eq_one maternity_isNetMaternity
  exact (hs r hr).trans (hs 1 charFun_maternity_one).symm

end DomainsTest.Biology.Ecology.LotkaCharacteristicRoot
