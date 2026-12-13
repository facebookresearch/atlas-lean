/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.PeriodicLinearForcing
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.NormNum

open Set MeasureTheory Function MathlibExt.Analysis.ODE

-- With no forcing or growth, every initial value gives a period-one solution.
example : {c : ℝ | ∃ y : ℝ → ℝ, Continuous y ∧ y 0 = c ∧ Periodic y 1 ∧
    ∀ t, y t = y 0 + ∫ _ in (0 : ℝ)..t, (0 : ℝ)} = univ := by
  have H := periodic_initial_values (r := fun _ ↦ (0 : ℝ)) (g := fun _ ↦ (0 : ℝ)) (T := 1)
    continuous_const.locallyIntegrable continuous_const (fun _ ↦ rfl) (fun _ ↦ rfl)
  simpa using H

-- A nonzero constant forcing with zero growth cannot have a period-one solution.
example : {c : ℝ | ∃ y : ℝ → ℝ, Continuous y ∧ y 0 = c ∧ Periodic y 1 ∧
    ∀ t, y t = y 0 + t} = ∅ := by
  have H := periodic_initial_values (r := fun _ ↦ (0 : ℝ)) (g := fun _ ↦ (1 : ℝ)) (T := 1)
    continuous_const.locallyIntegrable continuous_const (fun _ ↦ rfl) (fun _ ↦ rfl)
  simpa using H

-- For unit homogeneous growth the only initial value giving a period-one solution is zero.
example : {c : ℝ | ∃ y : ℝ → ℝ, Continuous y ∧ y 0 = c ∧ Periodic y 1 ∧
    ∀ t, y t = y 0 + ∫ s in (0 : ℝ)..t, y s} = {0} := by
  have H := periodic_initial_values (r := fun _ ↦ (1 : ℝ)) (g := fun _ ↦ (0 : ℝ)) (T := 1)
    continuous_const.locallyIntegrable continuous_const (fun _ ↦ rfl) (fun _ ↦ rfl)
  simpa using H

-- Jiří Lebl, *Basic Analysis I*, v6.3, §6.3, Exercise 6.3.6, p. 252 concerns the initial-value
-- problem. For its instance y' + y = 3, the following whole-line boundedness test is additional.
example (y : ℝ → ℝ) (hy : ∀ t, HasDerivAt y (3 - y t) t) :
    Bornology.IsBounded (range y) ↔ y 0 = 3 := by
  let r (_ : ℝ) := (-1 : ℝ)
  let g (_ : ℝ) := (3 : ℝ)
  have hc : Continuous y := continuous_iff_continuousAt.mpr fun t ↦ (hy t).continuousAt
  have eqn (t : ℝ) : y t = y 0 + ∫ s in (0 : ℝ)..t, r s * y s + g s := by
    have hd (s : ℝ) : HasDerivAt y (r s * y s + g s) s := by
      simpa [r, g, sub_eq_neg_add] using hy s
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
      ((continuous_const.mul hc |>.add continuous_const).intervalIntegrable _ _)]
    ring
  have eq3 (t : ℝ) : (3 : ℝ) = 3 + ∫ s in (0 : ℝ)..t, r s * 3 + g s := by norm_num [r, g]
  have E := periodic_iff_weighted_balance (T := 1) continuous_const.locallyIntegrable
    continuous_const (fun _ ↦ rfl) (fun _ ↦ rfl) hc eqn
  have C := (periodic_iff_weighted_balance (T := 1) (y := fun _ ↦ 3)
    continuous_const.locallyIntegrable continuous_const (fun _ ↦ rfl) (fun _ ↦ rfl)
    continuous_const eq3).mp (fun _ ↦ rfl)
  rw [bounded_range_iff_periodic (T := 1) one_ne_zero continuous_const.locallyIntegrable
    continuous_const (fun _ ↦ rfl) (fun _ ↦ rfl) hc eqn, E, ← C]
  have hn : 1 - Real.exp (∫ s in (0 : ℝ)..1, r s) ≠ 0 := by
    apply sub_ne_zero.mpr; intro e
    have h := (Real.exp_eq_one_iff _).mp e.symm
    norm_num [r] at h
  exact mul_right_inj' hn
