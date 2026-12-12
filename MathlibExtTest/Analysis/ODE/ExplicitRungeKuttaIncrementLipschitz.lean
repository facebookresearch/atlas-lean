/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.ExplicitRungeKuttaIncrementLipschitz

open Set
open MathlibExt.Analysis.ODE.ImplicitRungeKutta
open ButcherTableau

-- An explicit two-stage tableau whose weights sum to one.
private noncomputable def pair : ButcherTableau 2 where
  a := !![0, 0; -2, 0]
  b := ![-1, 2]
  c := ![0, 1 / 2]

private theorem pair_explicit : pair.IsExplicit := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num [pair] at *

private theorem time_increment (t y h : ℝ) : pair.increment (fun t _ : ℝ ↦ t) t y h = t + h := by
  simp [increment, stageField, pair, Fin.sum_univ_two, smul_eq_mul]
  ring

private theorem time_truncation (t : ℝ) {h : ℝ} (hh : h ≠ 0) :
    pair.truncation (fun t _ : ℝ ↦ t) (fun x ↦ x ^ 2 / 2) t h = -(h / 2) := by
  rw [truncation, time_increment, smul_eq_mul]
  field_simp
  ring

-- With zero Lipschitz constant the order bound is read as `K (X - x₀) hᵖ`: two half-steps
-- for `y' = t` on `[0, 1]` give error at most `(1/2) · 1 · (1/2)`.
example : ‖(1 : ℝ) ^ 2 / 2 - pair.trajectory (fun t _ : ℝ ↦ t) 0 (1 / 2) 0 2‖ ≤ 1 / 4 := by
  have H := (lipschitz_increment_and_convergence pair pair_explicit (f := fun t _ : ℝ ↦ t)
    (x₀ := 0) (X := 1) (L := 0) continuous_fst.continuousOn
    (fun t _ ↦ LipschitzWith.const t)).2.2.2 (fun t ↦ t ^ 2 / 2) 1 (1 / 2) 1 (1 / 2) 2
    (by norm_num) (by constructor <;> norm_num) (by norm_num)
    (by
      intro k hk i
      have hk' : k = 0 ∨ k = 1 := by omega
      rcases hk' with rfl | rfl <;> fin_cases i <;> norm_num [pair])
    (by intro k _; rw [time_truncation _ (by norm_num)]; norm_num)
  norm_num [incrementBound] at H
  simpa using H
