/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.ShannonRadialPartition
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

open InformationTheory MeasureTheory

-- In one dimension the factor V = 2 matters: exp(-2|x|) integrates to one.
example : (∫ x : ℝ, Real.exp (-(2 : ℝ) * |x|)) = 1 := by
  have hV : (volume : Measure ℝ).real (Metric.closedBall (0 : ℝ) 1) = 2 := by
    rw [measureReal_def, Real.closedBall_eq_Icc, Real.volume_Icc]
    norm_num
  have H := shannon_radial_partition (volume : Measure ℝ)
    (r := 1) (D := 1) (by norm_num) (by norm_num)
  have h := (H.2.2.1 2 (by norm_num)).2
  norm_num [Module.finrank_self, Real.norm_eq_abs, hV, Real.Gamma_ofNat_eq_factorial,
    Real.rpow_neg_one] at h ⊢; assumption

-- The ordinary function-space norm on ℝ² is the sup norm, not the Euclidean norm.
-- For first-power distortion and budget one, the unique maximizing slope is two.
example (s : ℝ) (hs : 0 < s) :
    let score := fun t : ℝ =>
      -Real.log (∫ w : Fin 2 → ℝ, Real.exp (-t * ‖w‖)) - t
    score s = score 2 ↔ s = 2 := by
  intro score
  let μ : Measure (Fin 2 → ℝ) := volume
  let V := μ.real (Metric.closedBall (0 : Fin 2 → ℝ) 1)
  let C := 2 * Real.log 2 - 2 - Real.log (Real.Gamma 3 * V)
  have H := shannon_radial_partition μ (r := 1) (D := 1) (by norm_num) (by norm_num)
  have eq_value (t : ℝ) (ht : 0 < t) : score t = C ↔ t = 2 := by
    have h := (H.2.2.2 t ht).2
    norm_num [score, C, V, μ, Module.finrank_fin_fun] at h ⊢; assumption
  rw [(eq_value 2 (by norm_num)).mpr rfl]
  exact eq_value s hs
