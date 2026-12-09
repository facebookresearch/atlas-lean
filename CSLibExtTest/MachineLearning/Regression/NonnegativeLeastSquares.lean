/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Regression.NonnegativeLeastSquares

/-! # Boundary and nonunique orthant minimizers -/

open Cslib.MachineLearning.LeastSquares

-- The unconstrained optimum is −1; the constrained optimum is zero, with residual one.
example : IsMinOn (rss (Matrix.of fun (_ : Fin 1) (_ : Unit) => 1) (fun _ => -1))
    (Set.Ici 0) 0 := by
  intro v hv
  have h : 0 ≤ v () := hv ()
  simp [rss_eq_sum, Matrix.mulVec, dotProduct]
  rw [abs_of_nonpos (by linarith : -1 - v () ≤ 0)]
  linarith

-- A silent column gives infinitely many optimal feasible coefficients with residual one.
example (z : ℝ) (hz : 0 ≤ z) :
    let A := Matrix.of fun j k : Fin 2 => if k = 0 ∧ j = 0 then (1 : ℝ) else 0
    let y := fun j : Fin 2 => if j = 0 then (2 : ℝ) else 1
    let u := fun k : Fin 2 => if k = 0 then (2 : ℝ) else z
    0 ≤ u ∧ rss A y u = 1 ∧ IsMinOn (rss A y) (Set.Ici 0) u := by
  dsimp only
  refine ⟨fun k => ?_, ?_, fun v _ => ?_⟩
  · change 0 ≤ if k = 0 then 2 else z
    split <;> positivity
  · norm_num [rss_eq_sum, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · norm_num [rss_eq_sum, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    exact sq_nonneg _

example : ∃ u : Fin 2 → ℝ, 0 ≤ u ∧ IsMinOn (rss (fun (_ : Fin 1) _ => 0) 1) (Set.Ici 0) u :=
  exists_nnls _ _

-- Opposite columns admit unbounded cancelling coefficients. An NNLS fit still attains zero error.
example : let A := Matrix.of fun (_ : Fin 1) (k : Fin 2) => if k = 0 then (1 : ℝ) else -1
    let y := fun _ : Fin 1 => (-3 : ℝ)
    ∃ u : Fin 2 → ℝ, 0 ≤ u ∧ IsMinOn (rss A y) (Set.Ici 0) u ∧ rss A y u = 0 := by
  intro A y
  obtain ⟨u, hu, hmin⟩ := exists_nnls A y
  let v (k : Fin 2) : ℝ := if k = 0 then 0 else 3
  have hv : 0 ≤ v := fun k => by simp [v, apply_ite]
  have hz : rss A y v = 0 := by
    norm_num [rss_eq_sum, A, y, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  exact ⟨u, hu, hmin, le_antisymm ((hmin hv).trans_eq hz)
    (by rw [rss_eq_sum]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _)⟩
