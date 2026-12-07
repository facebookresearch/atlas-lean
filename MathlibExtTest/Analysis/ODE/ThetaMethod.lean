/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.ThetaMethod
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.Ring.Basic

open MetaMathlibExt.ODE

-- The field depends on both its arguments, so evaluating it at the wrong endpoint matters.
example : IsThetaStep (fun t y : ℝ ↦ t + y) 0 0 (1 / 2) 1 (3 / 2) := by
  apply isThetaStep_zero_iff.mpr
  norm_num [smul_eq_mul]

example : IsThetaStep (fun t y : ℝ ↦ t + y) 1 0 (1 / 2) 1 (5 / 2) := by
  apply isThetaStep_one_iff.mpr
  norm_num [smul_eq_mul]

example : IsThetaStep (fun t y : ℝ ↦ t + y) (1 / 2) 0 (1 / 2) 1 (11 / 6) := by
  apply isThetaStep_half_iff.mpr
  norm_num [smul_eq_mul]

-- On [1, 5] with h = 2, the explicit Euler states for f(t, y) = t are 0, 2, 8.
example : ∃ u : Fin 3 → ℝ, u 0 = 0 ∧ ∀ n : Fin 2,
    IsThetaStep (fun t _ ↦ t) 0 (1 + (n.val : ℝ) * 2) 2 (u n.castSucc) (u n.succ) := by
  let u : Fin 3 → ℝ := fun i ↦ 2 * (i.val : ℝ) * (i.val : ℝ)
  have hu := (thetaMethod_uniformGrid_iff (fun t _ : ℝ ↦ t) 0 1 5 2 0 u).mpr (by
    constructor
    · norm_num [u]
    · intro n
      simp only [sub_zero, smul_eq_mul, u, Fin.val_castSucc, Fin.val_succ, Nat.cast_add,
        Nat.cast_one]
      norm_num
      ring1)
  have hh : (5 - 1 : ℝ) / (2 : ℕ) = 2 := by norm_num
  exact ⟨u, by simpa only [hh, Fin.val_castSucc] using hu⟩

-- For y' = y², implicit Euler with h = 1 and y₀ = 0 asks for z = z².
example : IsThetaStep (fun _ y : ℝ ↦ y * y) 1 0 1 0 0 ∧
    IsThetaStep (fun _ y : ℝ ↦ y * y) 1 0 1 0 1 := by
  constructor <;> apply isThetaStep_one_iff.mpr <;> norm_num [smul_eq_mul]

-- On [1, 5] with h = 2 and θ = 1/4, the two increments for f(t, y) = t are 3 and 7.
example : ∃ u : Fin 3 → ℝ, u 0 = 0 ∧ u 1 = 3 ∧ u 2 = 10 ∧
    IsThetaMethodRun (fun t _ ↦ t) (1 / 4) 1 5 2 0 u := by
  let u : Fin 3 → ℝ := Fin.cases 0 (Fin.cases 3 fun _ ↦ 10)
  have hFour : (0 : ℝ) < 4 := by norm_num
  refine ⟨u, rfl, rfl, rfl, div_nonneg zero_le_one hFour.le,
    (div_le_iff₀ hFour).2 (by norm_num), by norm_num, by decide, rfl, ?_⟩
  rw [Fin.forall_fin_two]
  constructor
  · unfold IsThetaStep
    change (3 : ℝ) = 0 + _
    norm_num [smul_eq_mul]
  · unfold IsThetaStep
    change (10 : ℝ) = 3 + _
    norm_num [smul_eq_mul]

-- The unrestricted step accepts θ = 2 and the states 0, 2; the classical run does not.
example : ∃ u : Fin 2 → ℝ, u 0 = 0 ∧
    (∀ n : Fin 1, IsThetaStep (fun t _ ↦ t) 2 ((n.val : ℝ) * 1) 1 (u n.castSucc) (u n.succ)) ∧
    ¬IsThetaMethodRun (fun t _ ↦ t) 2 0 1 1 0 u := by
  let u : Fin 2 → ℝ := Fin.cases 0 fun _ ↦ 2
  refine ⟨u, rfl, ?_, ?_⟩
  · rw [Fin.forall_fin_one, IsThetaStep]
    change (2 : ℝ) = 0 + _
    norm_num [smul_eq_mul]
  · intro h
    have hθ := h.2.1
    norm_num at hθ

-- For the zero field and constant zero states every algebraic step holds, even at h = 0.
example : ¬IsThetaMethodRun (fun _ _ ↦ 0) (-1) 0 1 1 0 (fun _ ↦ 0) := by
  intro h
  exact (not_le_of_gt (neg_lt_zero.mpr zero_lt_one)) h.1

example : ¬IsThetaMethodRun (fun _ _ ↦ 0) 0 1 1 1 0 (fun _ ↦ 0) := by
  intro h
  exact (lt_irrefl (1 : ℝ)) h.2.2.1

-- On a zero-subinterval mesh the step condition is vacuous, but N must be positive.
example : ¬IsThetaMethodRun (fun _ _ ↦ 0) 0 0 1 0 0 (fun _ ↦ 0) := by
  intro h
  exact (lt_irrefl (0 : ℕ)) h.2.2.2.1

-- All steps hold, but the prescribed initial value is different.
example : ¬IsThetaMethodRun (fun _ _ ↦ 0) 0 0 1 1 1 (fun _ ↦ 0) := by
  intro h
  exact zero_ne_one h.2.2.2.2.1

-- A correct initial state does not suffice when the first step gives the wrong interior state.
example : ¬IsThetaMethodRun (fun t _ ↦ t) (1 / 4) 1 5 2 0
    (Fin.cases 0 (Fin.cases 4 fun _ ↦ 10)) := by
  intro h
  have hStep := h.2.2.2.2.2 (0 : Fin 2)
  change (4 : ℝ) = 0 + _ at hStep
  norm_num [smul_eq_mul] at hStep
