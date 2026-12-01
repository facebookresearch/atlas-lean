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

open Domains.Biology.Ecology.LotkaCharacteristicRoot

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

-- On a unit interval, constant densities of height 1 and 2 have respective masses 1 and 2.
-- Compute the zero-rate characteristic integral separately from the unweighted integral.
private theorem constant_maternity_at_zero (c : ℝ) :
    charFun ((Icc 1 2).indicator fun _ : ℝ => c) 0 = c ∧
      (∫ a : ℝ, (Icc 1 2).indicator (fun _ : ℝ => c) a) = c := by
  constructor
  · rw [charFun_indicator _ _ measurableSet_Icc]
    simpa only [zero_mul, neg_zero, exp_zero, one_mul] using integral_const_Icc c
  · rw [integral_indicator measurableSet_Icc]
    exact integral_const_Icc c

example : charFun ((Icc 1 2).indicator fun _ : ℝ => (1 : ℝ)) 0 = 1 ∧
    (∫ a : ℝ, (Icc 1 2).indicator (fun _ : ℝ => (1 : ℝ)) a) = 1 :=
  constant_maternity_at_zero 1

example : charFun ((Icc 1 2).indicator fun _ : ℝ => (2 : ℝ)) 0 = 2 ∧
    (∫ a : ℝ, (Icc 1 2).indicator (fun _ : ℝ => (2 : ℝ)) a) = 2 :=
  constant_maternity_at_zero 2

-- The positive root at 1 has mass greater than 1, since the density is at least `exp 1`.
example : charFun maternity 1 = 1 ∧ 1 < ∫ a, maternity a := by
  refine ⟨charFun_maternity_one, ?_⟩
  rw [← charFun_zero, maternity, charFun_indicator _ _ measurableSet_Icc]
  simp only [zero_mul, neg_zero, exp_zero, one_mul]
  have hconst : IntegrableOn (fun _ : ℝ => exp 1) (Icc 1 2) :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  have hle := setIntegral_mono_on hconst continuous_exp.integrableOn_Icc measurableSet_Icc
    (fun _ ha => Real.exp_le_exp.mpr ha.1)
  rw [integral_const_Icc] at hle
  exact (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hle

-- For the reflected tilt the root is -1, and the density is at most `exp (-1)`.
example : charFun ((Icc 1 2).indicator fun a : ℝ => exp (-a)) (-1) = 1 ∧
    (∫ a : ℝ, (Icc 1 2).indicator (fun x : ℝ => exp (-x)) a) < 1 := by
  constructor
  · rw [charFun_indicator _ _ measurableSet_Icc]
    calc
      _ = ∫ _ in Icc (1 : ℝ) 2, (1 : ℝ) := by
        apply setIntegral_congr_fun measurableSet_Icc
        intro a _
        change exp (-((-1 : ℝ) * a)) * exp (-a) = 1
        rw [neg_one_mul, neg_neg, ← exp_add, add_neg_cancel, exp_zero]
      _ = 1 := integral_const_Icc 1
  · rw [integral_indicator measurableSet_Icc]
    have hconst : IntegrableOn (fun _ : ℝ => exp (-1)) (Icc 1 2) :=
      integrableOn_const isCompact_Icc.measure_lt_top.ne
    have hle := setIntegral_mono_on (continuous_id.neg.rexp.integrableOn_Icc) hconst
      measurableSet_Icc (fun _ ha => Real.exp_le_exp.mpr (neg_le_neg ha.1))
    rw [integral_const_Icc] at hle
    exact hle.trans_lt (Real.exp_lt_one_iff.mpr (by norm_num))

-- Client of the public sign theorem at the independently computed positive root.
example : 1 < ∫ a, maternity a :=
  (WantedExt.Biology.Ecology.LotkaCharacteristicEquationWanted.sign_of_charFun_eq_one
    maternity_isNetMaternity charFun_maternity_one).1.mp zero_lt_one

end DomainsTest.Biology.Ecology.LotkaCharacteristicRoot
