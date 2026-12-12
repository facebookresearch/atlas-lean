/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.HuberGroupLassoGRN
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # A two-course fit with a partially zero active block -/

@[expose] public section

open GeneNetwork.HuberGroupLasso

example : datasetWeight (m := 2) ![1, 3] 1 = 3 / 4 := by
  norm_num [datasetWeight, Fin.sum_univ_two]

private noncomputable def twoCourseRow (B : Fin 2 → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  rowObjective (fun _ ↦ 1) (fun _ _ l ↦ if l = 1 then 1 else 0)
    (fun k _ ↦ if k = 0 then 2 else 0) 2 1 B

private theorem twoCourseRow_eq (B : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    twoCourseRow B = (1 / 2) * Real.huberLoss 2 (2 - B 1 0) +
      (1 / 2) * Real.huberLoss 2 (-B 1 1) + (‖B 0‖ + ‖B 1‖) := by
  norm_num [twoCourseRow, rowObjective, datasetWeight, Fin.sum_univ_two]

private noncomputable def fitted (l : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  if l = 1 then EuclideanSpace.single 0 1 else 0

private theorem tangent (t : ℝ) : 2 * t - 1 ≤ Real.huberLoss 2 t := by
  unfold Real.huberLoss
  split_ifs with h
  · nlinarith [sq_nonneg (t - 1)]
  · norm_num at h ⊢
    nlinarith [le_abs_self t]

-- With one transition per course, the weight is 1/2. A subgradient bound proves that
-- this is a global minimizer, not just a candidate with a small objective value.
example : (∀ B, twoCourseRow fitted ≤ twoCourseRow B) ∧
    fitted 1 0 ≠ 0 ∧ fitted 1 1 = 0 := by
  constructor
  · intro B
    have hfit : twoCourseRow fitted = 3 / 2 := by
      rw [twoCourseRow_eq]
      norm_num [fitted, EuclideanSpace.single, PiLp.single_apply, Real.huberLoss]
    rw [hfit, twoCourseRow_eq]
    have he : B 1 0 ≤ ‖B 1‖ := (le_abs_self _).trans (PiLp.norm_apply_le (B 1) 0)
    have h0 := Real.huberLoss_nonneg 2 (-B 1 1)
    have ht := tangent (2 - B 1 0)
    linarith [norm_nonneg (B 0)]
  · norm_num [fitted, EuclideanSpace.single, PiLp.single_apply]

example : ¬ SharedTopology (fun (_ : Fin 2) l ↦ fitted l) := by
  intro h
  have he := h 0 1 (by decide) 1 0
  norm_num [fitted, EuclideanSpace.single, PiLp.single_apply] at he
