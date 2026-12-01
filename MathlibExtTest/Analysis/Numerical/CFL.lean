/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import MathlibExt.Analysis.Numerical.CFL

/-! # Tests for stencil influence and the CFL obstruction -/

open Filter Topology
open scoped ContDiff
open MathlibExt.Numerical.CFL

private def rightStep (_ : ℕ) (u : ℤ → ℤ) (j : ℤ) : ℤ := u (j + 1)

private theorem rightStep_local (m : ℕ) :
    IsLocalStencil (fun j k : ℤ => j + k) 1 (rightStep m) := by
  intro u v j agree
  exact agree 1 (by norm_num)

private def spike (index j : ℤ) : ℤ := if j = index then 1 else 0

-- A change four cells away cannot reach the origin in three radius-one steps.
example : advance rightStep 3 (spike 4) 0 = advance rightStep 3 (fun _ => 0) 0 := by
  apply advance_eq_of_agree (fun j k : ℤ => j + k) 1 (fun j => add_zero j) add_assoc
    rightStep rightStep_local
  intro k hk
  have hlt : k < 4 := lt_of_le_of_lt ((le_abs_self k).trans hk) (by norm_num)
  simp [spike, ne_of_lt hlt]

-- The right endpoint can reach the origin, so the radius is not off by one.
example : advance rightStep 3 (spike 3) 0 = 1 := by
  norm_num [advance, rightStep, spike]

private def cyclicShift (j : ZMod 5) (k : ℤ) : ZMod 5 := j + k

private def cyclicStep (_ : ℕ) (u : ZMod 5 → ℤ) (j : ZMod 5) : ℤ := u (j + 1)

-- At site 4, the right neighbor is site 0 on the five-cell periodic grid.
example : advance cyclicStep 1 (fun j => if j = 0 then (7 : ℤ) else 0) 4 = 7 := by
  decide

example (u v : ZMod 5 → ℤ) (h : ∀ k : ℤ, |k| ≤ 2 → u (cyclicShift 4 k) = v (cyclicShift 4 k)) :
    advance cyclicStep 2 u 4 = advance cyclicStep 2 v 4 := by
  apply advance_eq_of_agree cyclicShift 1
  · intro j
    simp [cyclicShift]
  · intro j k l
    simp [cyclicShift, Int.cast_add, add_assoc]
  · intro m u v j agree
    simpa [cyclicStep, cyclicShift] using agree 1 (by norm_num)
  · simpa using h

private def stationary (_ _ : ℕ) (u : ℤ → ℝ) : ℤ → ℝ := u

private theorem stationary_local (n m : ℕ) :
    IsLocalStencil (fun j k : ℤ => j + k) 0 (stationary n m) := by
  intro u v j agree
  simpa [stationary] using agree 0 (by norm_num)

-- A stationary scheme keeps any Euclidean point value unchanged but cannot approximate
-- advection with a nonzero characteristic speed.
example (mesh n : ℕ) (u : ℤ → ℝ) (j : ℤ) : advance (stationary mesh) n u j = u j := by
  induction n with
  | zero => rfl
  | succ n hn => simpa [advance, stationary] using hn

example : ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧
    ¬ Tendsto (refinedValue 1 1 stationary f) atTop (𝓝 (f (-1))) := by
  obtain ⟨f, hf, _, h⟩ := exists_nonconvergent_advection 0 (a := 1) (ratio := 1) (time := 1)
    (by norm_num) (by norm_num) (by norm_num) stationary stationary_local
  exact ⟨f, hf, by simpa using h⟩

example : ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ Function.Periodic f 4 ∧
    (∀ k : ℤ, f (((k + 12 : ℤ) : ℝ) * (1 / 3)) = f ((k : ℝ) * (1 / 3))) ∧
    ¬ Tendsto (refinedValue 1 1 stationary f) atTop (𝓝 (f (-1))) := by
  obtain ⟨f, hf, hP, hs, h⟩ := exists_periodic_nonconvergent_advection 0 4 (a := 1) (ratio := 1)
    (time := 1) (p := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) stationary stationary_local
  refine ⟨f, hf, hP, ?_, by simpa using h⟩
  intro k
  have hk := hs 2 k
  norm_num at hk ⊢
  exact hk

private noncomputable def laxFriedrichsTwo (_ _ : ℕ) (u : ℤ → ℝ) (j : ℤ) : ℝ :=
  3 / 2 * u (j - 1) - 1 / 2 * u (j + 1)

private theorem laxFriedrichsTwo_local (n m : ℕ) :
    IsLocalStencil (fun j k : ℤ => j + k) 1 (laxFriedrichsTwo n m) := by
  intro u v j agree
  have hleft : u (j - 1) = v (j - 1) := by
    simpa only [sub_eq_add_neg] using agree (-1) (by norm_num)
  have hright : u (j + 1) = v (j + 1) := agree 1 (by norm_num)
  simp only [laxFriedrichsTwo, hleft, hright]

-- At Courant number two, the Lax–Friedrichs stencil uses both nearest neighbors but
-- fails the radius-one CFL bound.
example : ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧
    ¬ Tendsto (refinedValue 1 1 laxFriedrichsTwo f) atTop (𝓝 (f (-2))) := by
  obtain ⟨f, hf, _, h⟩ := exists_nonconvergent_advection 1 (a := 2) (ratio := 1) (time := 1)
    (by norm_num) (by norm_num) (by norm_num) laxFriedrichsTwo laxFriedrichsTwo_local
  exact ⟨f, hf, by simpa using h⟩

-- The periodic theorem works at equality in the short-time bound: 1/6 + 1/3 = 1/2.
example : ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ Function.Periodic f 1 ∧
    ¬ Tendsto (refinedValue 1 (1 / 6) laxFriedrichsTwo f) atTop (𝓝 (f (-1 / 3))) := by
  obtain ⟨f, hf, hp, _, h⟩ := exists_periodic_nonconvergent_advection 1 6 (a := 2) (ratio := 1)
    (time := 1 / 6) (p := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) laxFriedrichsTwo laxFriedrichsTwo_local
  refine ⟨f, hf, hp, ?_⟩
  convert h using 2
  norm_num

private def doubleStep (_ _ : ℕ) (u : ℤ → ℝ) (j : ℤ) : ℝ := 2 * u j

private theorem advance_double (mesh n : ℕ) (j : ℤ) :
    advance (doubleStep mesh) n (fun _ => 1) j = (2 : ℝ) ^ n := by
  induction n with
  | zero => simp [advance]
  | succ n ih => simp [advance, doubleStep, ih, pow_succ, mul_comm]

-- The CFL inequality can hold even when a radius-one rule amplifies constant data at each step.
example : IsLocalStencil (fun j k : ℤ => j + k) 1 (doubleStep 0 0) ∧
    |(1 : ℝ)| * 1 ≤ 1 ∧ ∀ n, refinedValue 1 1 doubleStep (fun _ => 1) n = (2 : ℝ) ^ (n + 1) := by
  refine ⟨?_, by norm_num, fun n => advance_double n (n + 1) 0⟩
  intro u v j agree
  have h : u j = v j := by simpa using agree 0 (by norm_num)
  simp [doubleStep, h]
