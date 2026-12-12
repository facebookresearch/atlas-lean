/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Environmental.PartialAlleviation
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-!
# Tests for optimal partial alleviation
-/

open Real Set Domains.Economics.Environmental.PartialAlleviation

-- One catastrophe with benefit `B = 1`.
private def B1 : Fin 1 → ℝ := fun _ => 1

-- A linear log cost `k(s) = 2s`: the marginal benefit `1/(1 + p)` never exceeds the marginal
-- cost `2`, so no alleviation (`p* = 0`) is optimal, with multipliers `γ = 0`, `μ = 1`.
private noncomputable def kLin : Fin 1 → ℝ → ℝ := fun _ s => 2 * s
private noncomputable def kLin' : Fin 1 → ℝ → ℝ := fun _ _ => 2

private theorem kLin_convex : ∀ i, ConvexOn ℝ (Icc 0 1) (kLin i) := fun _ =>
  (convexOn_id (convex_Icc 0 1)).smul (by norm_num : (0 : ℝ) ≤ 2) |>.congr fun s _ => by
    simp [kLin, smul_eq_mul]

private theorem kLin_deriv :
    ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (kLin i) (kLin' i s) (Icc 0 1) s :=
  fun _ s _ => by
    have h := ((hasDerivAt_id s).const_mul (2 : ℝ)).hasDerivWithinAt (s := Icc (0 : ℝ) 1)
    simp only [mul_one] at h
    exact h

private theorem box0 : Box (fun _ : Fin 1 => (0 : ℝ)) := fun _ => ⟨le_rfl, zero_le_one⟩

example : marginal B1 kLin' (fun _ => 0) 0 = -1 := by
  simp [marginal, B1, kLin']; norm_num

-- The Kuhn–Tucker conditions hold at `0` with `γ = 0`, `μ = 1`.
example : KuhnTucker B1 kLin' (fun _ => 0) := fun _ =>
  ⟨0, 1, le_rfl, zero_le_one, by simp [marginal, B1, kLin']; norm_num, by ring, by ring⟩

-- Hence `0` maximizes the objective over the box.
example : ∀ p, Box p → objective B1 kLin p ≤ objective B1 kLin (fun _ => 0) :=
  (isMax_iff_kuhnTucker (fun _ => zero_le_one) kLin_convex kLin_deriv box0).mpr fun _ =>
    ⟨0, 1, le_rfl, zero_le_one, by simp [marginal, kLin']; norm_num, by ring, by ring⟩

-- A quadratic log cost `k(s) = s²`: at `p = 0` the marginal `1 − 0 = 1` is positive, so the
-- coordinate condition fails and `0` is not a maximizer (the optimum is interior).
private noncomputable def kSq' : Fin 1 → ℝ → ℝ := fun _ s => 2 * s

example : ¬ CoordCond B1 kSq' (fun _ => 0) := by
  intro h
  have := (h 0).1 (by norm_num)
  simp [marginal, B1, kSq'] at this
  linarith

-- The benefit identity `Bⱼ = Aⱼ / D`: with `η = 2`, `D = 1`, `A = 1` and `w = 1/2`,
-- `(1 − w)^(1−η) − 1 = 2 − 1 = 1 = A / D`.
example : (1 - (1 / 2 : ℝ)) ^ ((1 : ℝ) - 2) - 1 = 1 / 1 := by
  refine benefit_eq (η := 2) (D := 1) (A := 1) one_pos ?_
  norm_num [Real.rpow_neg_one]

-- An upper endpoint: zero log cost and `B = 1`, so full alleviation `p* = 1` is optimal with
-- `d(1) = 1/2`, `γ = 1/2`, `μ = 0` (this exercises the left derivative at `1`).
private def kZero : Fin 1 → ℝ → ℝ := fun _ _ => 0
private def kZero' : Fin 1 → ℝ → ℝ := fun _ _ => 0

private theorem box1 : Box (fun _ : Fin 1 => (1 : ℝ)) := fun _ => ⟨zero_le_one, le_rfl⟩

example : ∀ p, Box p → objective B1 kZero p ≤ objective B1 kZero (fun _ => 1) :=
  (isMax_iff_kuhnTucker (fun _ => zero_le_one) (fun _ => convexOn_const 0 (convex_Icc 0 1))
    (fun _ s _ => hasDerivWithinAt_const s _ 0) box1).mpr fun _ =>
    ⟨1 / 2, 0, by norm_num, le_rfl, by simp [marginal, B1]; norm_num, by ring, by ring⟩

-- A welfare comparison with a nonzero tax: one type, `η = 2`, `D = A = 1`, `w = 1/2` (so
-- `(1 − w)^(1−η) = 2 = (D + A)/D` and `B = 1`) and `τ(s) = s/4`. Welfare is `−1` at `p = 0` and
-- `(4/3)/(−2) = −2/3` at `p = 1`; the theorem turns `W(0) ≤ W(1)` into `F(0) ≤ F(1)`, here
-- `0 ≤ log 2 − log(4/3) = log(3/2)`.
private noncomputable def τq : Fin 1 → ℝ → ℝ := fun _ s => s / 4

private theorem hw2 : ∀ j : Fin 1, (1 - (fun _ : Fin 1 => (1 / 2 : ℝ)) j) ^ ((1 : ℝ) - 2) =
    (1 + (fun _ : Fin 1 => (1 : ℝ)) j) / 1 := fun _ => by
  norm_num [Real.rpow_neg_one]

example : welfareAfter 2 1 (fun _ : Fin 1 => (1 : ℝ)) τq (fun _ => 0) = -1 := by
  simp [welfareAfter, τq]; norm_num

example : welfareAfter 2 1 (fun _ : Fin 1 => (1 : ℝ)) τq (fun _ => 1) = -2 / 3 := by
  simp [welfareAfter, τq]; norm_num [Real.rpow_neg_one]

example : objective (fun j : Fin 1 => (1 - (fun _ : Fin 1 => (1 / 2 : ℝ)) j) ^ ((1 : ℝ) - 2) - 1)
      (logCost 2 τq) (fun _ => 0) ≤
    objective (fun j : Fin 1 => (1 - (fun _ : Fin 1 => (1 / 2 : ℝ)) j) ^ ((1 : ℝ) - 2) - 1)
      (logCost 2 τq) (fun _ => 1) := by
  refine (welfareAfter_le_iff (by norm_num) one_pos (fun _ => zero_le_one) hw2
    (fun _ s hs => ⟨by simp [τq]; linarith [hs.1], by simp [τq]; linarith [hs.2]⟩)
    box0 box1).mp ?_
  have h0 : welfareAfter 2 1 (fun _ : Fin 1 => (1 : ℝ)) τq (fun _ => 0) = -1 := by
    simp [welfareAfter, τq]; norm_num
  have h1 : welfareAfter 2 1 (fun _ : Fin 1 => (1 : ℝ)) τq (fun _ => 1) = -2 / 3 := by
    simp [welfareAfter, τq]; norm_num [Real.rpow_neg_one]
  rw [h0, h1]; norm_num
