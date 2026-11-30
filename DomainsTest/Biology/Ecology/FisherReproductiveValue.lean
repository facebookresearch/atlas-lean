/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.FisherReproductiveValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Tests for Fisher's reproductive value -/

open Domains.Biology.Ecology.FisherReproductiveValue
open WantedExt.Biology.Ecology.FisherReproductiveValueWanted
open MeasureTheory Set Real
open scoped Topology

-- With growth and mortality both one, this choice makes discounted surviving fecundity linear
-- up to age one, while the multiplier in reproductive value is still nonconstant.
private noncomputable def fecundity (x : ℝ) : ℝ := exp (2 * x) * max (2 - 2 * x) 0

private theorem fecundity_eq_zero (x : ℝ) (hx : 1 < x) : fecundity x = 0 := by
  rw [fecundity, max_eq_right (by linarith), mul_zero]

private theorem weighted_fecundity (y : ℝ) :
    exp (-y) * exp (-y) * fecundity y = max (2 - 2 * y) 0 := by
  simp only [fecundity, ← mul_assoc, ← exp_add]
  rw [show -y + -y + 2 * y = 0 by ring, exp_zero, one_mul]

private theorem integral_fecundity (x : ℝ) (hx : x ≤ 1) :
    (∫ y in x..1, max (2 - 2 * y) 0) = (1 - x) ^ 2 := by
  calc
    (∫ y in x..1, max (2 - 2 * y) 0) = ∫ y in x..1, (2 - 2 * y) := by
      apply intervalIntegral.integral_congr
      intro y hy
      rw [uIcc_of_le hx] at hy
      exact max_eq_left (by linarith [hy.2])
    _ = (1 - x) ^ 2 := by
      have hderiv (y : ℝ) : HasDerivAt (fun t : ℝ => -((1 - t) ^ 2)) (2 - 2 * y) y := by
        have hpow : HasDerivAt (fun t : ℝ => -((1 - t) ^ 2)) _ y :=
          (((hasDerivAt_id y).const_sub 1).pow 2).neg
        convert hpow using 1
        simp only [id_eq, Nat.reduceSub, pow_one, Nat.cast_ofNat]
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hderiv y)
        ((continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
      ring

private theorem value_eq (x : ℝ) (hx : x ≤ 1) :
    reproductiveValue (fun y => exp (-y)) fecundity 1 x = exp (2 * x) * (1 - x) ^ 2 := by
  rw [reproductiveValue_eq_intervalIntegral hx fecundity_eq_zero]
  simp only [one_mul, weighted_fecundity, integral_fecundity x hx, ← exp_sub]
  rw [show x - -x = 2 * x by ring]

-- Compute the birth value from the integral, without the normalization theorem.
example : reproductiveValue (fun y => exp (-y)) fecundity 1 0 = 1 := by
  rw [value_eq 0 zero_le_one]
  norm_num

-- The independently computed value is exp(2x) * (1 - x)^2 near age 1/2.
-- Its derivative there is -exp(1) / 2.
example : HasDerivAt (reproductiveValue (fun y => exp (-y)) fecundity 1)
    (-exp 1 / 2) (1 / 2) := by
  apply HasDerivAt.congr_of_eventuallyEq _
    (Filter.Eventually.mono (Iio_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1)) fun x hx =>
      value_eq x (le_of_lt hx))
  have he := ((hasDerivAt_id (1 / 2 : ℝ)).const_mul 2).exp
  have hp := ((hasDerivAt_id (1 / 2 : ℝ)).const_sub 1).pow 2
  have hprod : HasDerivAt (fun x : ℝ => exp (2 * x) * (1 - x) ^ 2) _ (1 / 2) := he.mul hp
  convert hprod using 1
  norm_num [id_eq]
  ring

-- The life-table hypotheses hold for this concrete model.
private theorem exampleLifeTable : IsLifeTable (fun x => exp (-x)) (fun _ => 1) fecundity 1 1 := by
  refine IsLifeTable.mk zero_lt_one (by simp) (fun x _ => exp_pos (-x))
    continuous_const.continuousOn ?_ ?_ ?_ fecundity_eq_zero ?_
  · intro x _
    simpa using ((hasDerivAt_id x).neg.exp).hasDerivWithinAt (s := Ici 0)
  · have he : Continuous (fun y : ℝ => exp (2 * y)) :=
      continuous_exp.comp (continuous_const.mul continuous_id)
    exact (he.mul
      ((continuous_const.sub (continuous_const.mul continuous_id)).max continuous_const)).continuousOn
  · intro x _
    exact mul_nonneg (exp_pos _).le (le_max_right _ _)
  · simp only [one_mul, weighted_fecundity]
    calc
      (∫ y in Ioi (0 : ℝ), max (2 - 2 * y) 0) = ∫ y in Ioc 0 1, max (2 - 2 * y) 0 := by
        apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
        intro y hy
        have hy' : 1 < y := lt_of_not_ge fun hle => hy.2 ⟨hy.1, hle⟩
        exact max_eq_right (by linarith)
      _ = 1 := by
        rw [← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
          integral_fecundity 0 zero_le_one]
        norm_num

-- A client of the public balance theorem at the end of the fertile ages.
example : HasDerivAt (reproductiveValue (fun y => exp (-y)) fecundity 1) 0 1 := by
  have hv1 : reproductiveValue (fun y => exp (-y)) fecundity 1 1 = 0 := by
    rw [value_eq 1 le_rfl]
    simp
  have hb1 : fecundity 1 = 0 := by simp [fecundity]
  simpa [hv1, hb1] using
    (reproductiveValue_zero_and_hasDerivAt exampleLifeTable).2 1 zero_lt_one
