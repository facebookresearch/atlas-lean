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
