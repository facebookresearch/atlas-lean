/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Optimization.MaxDiCutRelaxation
import Mathlib.Tactic.NormNum

/-! # Tests for the directed semidefinite relaxation -/

open scoped NNReal
open MathlibExt.Combinatorics.Optimization.GoemansWilliamson.MaxDiCut

/-- Two opposite arcs with different weights and two nonzero loop weights. -/
private def w (i j : Fin 2) : ℝ≥0 :=
  if i = j then 11 else if i = 0 then 3 else 7

/-- Cut `{0}` with reference sign `−1`, also assigned to its tail vertex. -/
private noncomputable def signs (i : Option (Fin 2)) : ℝ :=
  if i = some 1 then 1 else -1

example : cutWeight w {0} = 3 := by
  norm_num [cutWeight, w, Fin.sum_univ_two]

example : cutWeight w {1} = 7 := by
  norm_num [cutWeight, w, Fin.sum_univ_two]

example : sdpObjective w (fun i j => signs i * signs j) = 3 := by
  norm_num [sdpObjective, signs, w, arcScore, Fin.sum_univ_two]

/-- A cut representation with the opposite reference sign has the same score. -/
example : sdpObjective w (fun i j => (-signs i) * (-signs j)) = 3 := by
  simpa only [neg_mul_neg] using
    (show sdpObjective w (fun i j => signs i * signs j) = 3 by
      norm_num [sdpObjective, signs, w, arcScore, Fin.sum_univ_two])

example : vectorObjective w signs = 3 := by
  norm_num [vectorObjective_eq_sum, signs, w, arcScore, RCLike.inner_apply, Fin.sum_univ_two]

example : arcScore (-1 / 2) (1 / 2) (1 / 2) = -1 / 8 := by
  norm_num [arcScore]

example : betaRatio 0 = 1 := by
  have h := Real.pi_ne_zero
  unfold betaRatio
  rw [Real.cos_zero]
  field_simp
  ring

example : betaRatio (Real.pi / 3) = 4 / 5 := by
  have h := Real.pi_ne_zero
  unfold betaRatio
  rw [Real.cos_pi_div_three]
  field_simp
  ring

example : Real.arccos (-(1 / 3 : ℝ)) ∉ betaDomain := by
  intro h
  exact (lt_irrefl _) h.2

/-- Attainment and strict lower bound for `beta`. -/
example : IsLeast (betaRatio '' betaDomain) beta ∧ (0.79607 : ℝ) < beta :=
  isLeast_beta_and_lt

/-- Per-arc bound on collinear unit vectors `(1, 1, -1)` (matching cut arc, `arcScore = 1`). -/
example : beta * arcScore (inner ℝ (1 : ℝ) 1) (inner ℝ (1 : ℝ) (-1)) (inner ℝ (1 : ℝ) (-1)) ≤
    1 - (Real.arccos (inner ℝ (1 : ℝ) 1) + Real.arccos (-(inner ℝ (1 : ℝ) (-1))) +
      Real.arccos (-(inner ℝ (1 : ℝ) (-1)))) / (2 * Real.pi) :=
  beta_mul_arcScore_le (1 : ℝ) 1 (-1) (by norm_num) (by norm_num) (by norm_num)

/-- Per-arc bound when `arcScore = 0` (`r = u = v = 1`, non-crossing arc). -/
example : beta * arcScore (inner ℝ (1 : ℝ) 1) (inner ℝ (1 : ℝ) 1) (inner ℝ (1 : ℝ) 1) ≤
    1 - (Real.arccos (inner ℝ (1 : ℝ) 1) + Real.arccos (-(inner ℝ (1 : ℝ) 1)) +
      Real.arccos (-(inner ℝ (1 : ℝ) 1))) / (2 * Real.pi) :=
  beta_mul_arcScore_le (1 : ℝ) 1 1 (by norm_num) (by norm_num) (by norm_num)

/-- Per-arc bound at an equilateral-triangle triple where `arcScore = 1/2` (angles `2π/3`). -/
example : beta * arcScore (inner ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
      (WithLp.toLp 2 ![-1 / 2, Real.sqrt 3 / 2]))
    (inner ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
      (WithLp.toLp 2 ![1 / 2, Real.sqrt 3 / 2]))
    (inner ℝ (WithLp.toLp 2 ![-1 / 2, Real.sqrt 3 / 2] : EuclideanSpace ℝ (Fin 2))
      (WithLp.toLp 2 ![1 / 2, Real.sqrt 3 / 2])) ≤
    1 - (Real.arccos (inner ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
        (WithLp.toLp 2 ![-1 / 2, Real.sqrt 3 / 2])) +
      Real.arccos (-(inner ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
        (WithLp.toLp 2 ![1 / 2, Real.sqrt 3 / 2]))) +
      Real.arccos (-(inner ℝ (WithLp.toLp 2 ![-1 / 2, Real.sqrt 3 / 2] : EuclideanSpace ℝ (Fin 2))
        (WithLp.toLp 2 ![1 / 2, Real.sqrt 3 / 2])))) / (2 * Real.pi) := by
  refine beta_mul_arcScore_le _ _ _ ?_ ?_ ?_
  · exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0
  · rw [EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
    norm_num
  · rw [EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
    norm_num
