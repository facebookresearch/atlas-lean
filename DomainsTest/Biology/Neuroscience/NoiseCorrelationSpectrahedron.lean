/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.NoiseCorrelationSpectrahedron
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! # Fixed-variance populations in one, two and three dimensions -/

@[expose] public section

open Matrix PopulationCode Set

-- With one unit-variance neuron the entire spectrahedron has determinant one.
example {A : Matrix (Fin 1) (Fin 1) ℝ} (h : A ∈ noiseCovariances (fun _ => 1)) : A.det = 1 := by
  exact (det_fin_one A).trans (congrFun h.2 0)

private def pair (r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, r; r, 1]

private theorem pair_information {r : ℝ} (hr₁ : r ≠ 1) (hr₂ : r ≠ -1) :
    linearFisherInformation ![1, 1] (pair r) = 2 / (1 + r) := by
  have hn : 1 - r * r ≠ 0 := by
    intro he
    have h : (r - 1) * (r + 1) = 0 := by linarith only [he]
    rcases mul_eq_zero.mp h with h | h
    · exact hr₁ (by linarith)
    · exact hr₂ (by linarith)
  have hp : 1 + r ≠ 0 := by intro h; apply hr₂; linarith
  simp [linearFisherInformation, pair, Matrix.inv_def, det_fin_two_of, adjugate_fin_two_of,
    Ring.inverse_eq_inv, mulVec, dotProduct, Fin.sum_univ_succ, Matrix.smul_apply]
  field_simp
  <;> ring

-- Both signs, compared with independent noise. The endpoints are nonsingular.
example : linearFisherInformation ![1, 1] (pair (-(1 / 2))) = 4 ∧
    linearFisherInformation ![1, 1] (pair 0) = 2 ∧
    linearFisherInformation ![1, 1] (pair (1 / 2)) = 4 / 3 ∧
    (pair (-(1 / 2))).det = 3 / 4 := by
  norm_num [pair, linearFisherInformation,
    Matrix.inv_def, det_fin_two_of, adjugate_fin_two_of, Ring.inverse_eq_inv,
    mulVec, dotProduct, Fin.sum_univ_succ, Matrix.smul_apply]

-- On the entire allowed correlation interval the left endpoint is optimal, not singular.
example : IsMaxOn (fun r => linearFisherInformation ![1, 1] (pair r))
    (Icc (-(1 / 2) : ℝ) (1 / 2)) (-(1 / 2)) := by
  intro r hr
  obtain ⟨hlo, hhi⟩ := hr
  change linearFisherInformation ![1, 1] (pair r) ≤ linearFisherInformation _ _
  rw [pair_information (by linarith) (by linarith), pair_information (by norm_num) (by norm_num)]
  apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
  linarith

private def triple (r : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![1, r, r; r, 1, r; r, r, 1]

-- All three tuning slopes are positive. The two correlated matrices have positive determinants,
-- and opposite-sign correlations help while matching-sign correlations hurt in this example.
example : linearFisherInformation ![1, 1, 1] (triple (-(1 / 4))) = 6 ∧
    linearFisherInformation ![1, 1, 1] (triple 0) = 3 ∧
    linearFisherInformation ![1, 1, 1] (triple (1 / 4)) = 2 ∧
    (triple (-(1 / 4))).det = 25 / 32 ∧ (triple (1 / 4)).det = 27 / 32 := by
  norm_num [linearFisherInformation, triple, Matrix.inv_def, det_fin_three, adjugate_fin_three_of,
    Ring.inverse_eq_inv, mulVec, dotProduct, Fin.sum_univ_succ, Matrix.smul_apply]
