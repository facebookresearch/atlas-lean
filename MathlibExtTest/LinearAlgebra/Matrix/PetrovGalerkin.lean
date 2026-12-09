/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import MathlibExt.LinearAlgebra.Matrix.PetrovGalerkin

/-! # Tests for Petrov–Galerkin projection -/

open Matrix
open scoped Matrix

private def system : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 0, 1]
private def rhs : Fin 2 → ℝ := ![2, 5]
private def start : Fin 2 → ℝ := ![1, 1]
private def trial : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
private def test : Matrix (Fin 2) (Fin 1) ℝ := !![1; 1]
private def singularTest : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
private noncomputable def approximate : Fin 2 → ℝ := ![5 / 2, 1]

private theorem oblique_approximation :
    system.IsPetrovGalerkinApproximation rhs start (LinearMap.range trial.mulVecLin)
      (LinearMap.range test.mulVecLin) approximate := by
  apply (petrovGalerkin_iff_exists system rhs start approximate trial test).mpr
  refine ⟨![3 / 2], ?_, ?_⟩
  · funext i
    fin_cases i <;>
      norm_num [approximate, start, trial, Matrix.mulVec, dotProduct, Fin.sum_univ_one]
  · funext i
    fin_cases i
    norm_num [system, rhs, start, trial, test, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_one, Fin.sum_univ_two]

-- A nonzero affine starting point and different trial and test spaces give a unique solution.
example : ∃! x, system.IsPetrovGalerkinApproximation rhs start (LinearMap.range trial.mulVecLin)
    (LinearMap.range test.mulVecLin) x := by
  have hdet : IsUnit (testᵀ * system * trial).det := by
    rw [Matrix.det_fin_one]
    have h : (testᵀ * system * trial) 0 0 = 2 := by
      norm_num [system, trial, test, Matrix.mul_apply, Fin.sum_univ_two]
    rw [h]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  refine ⟨approximate, oblique_approximation, ?_⟩
  intro x hx
  exact ((petrovGalerkin_iff_eq_of_isUnit_det system rhs start x trial test hdet).mp hx).trans
    (((petrovGalerkin_iff_eq_of_isUnit_det system rhs start approximate trial test hdet).mp
      oblique_approximation).symm)

-- The same point is not Galerkin: its residual is not orthogonal to the trial space.
example : ¬ system.IsPetrovGalerkinApproximation rhs start (LinearMap.range trial.mulVecLin)
    (LinearMap.range trial.mulVecLin) approximate := by
  intro h
  obtain ⟨y, hx, hy⟩ := (petrovGalerkin_iff_exists system rhs start approximate trial trial).mp h
  have hx₀ := congrFun hx 0
  have hy₀ := congrFun hy 0
  norm_num [approximate, start, trial, Matrix.mulVec, dotProduct, Fin.sum_univ_one] at hx₀
  norm_num [system, rhs, start, trial, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_one, Fin.sum_univ_two] at hy₀
  linarith

-- Orthogonality to the second coordinate instead gives an inconsistent reduced system.
example : ¬ ∃ x, system.IsPetrovGalerkinApproximation rhs start (LinearMap.range trial.mulVecLin)
    (LinearMap.range singularTest.mulVecLin) x := by
  rintro ⟨x, hx⟩
  obtain ⟨y, _, hy⟩ := (petrovGalerkin_iff_exists system rhs start x trial singularTest).mp hx
  have h := congrFun hy 0
  norm_num [system, rhs, start, trial, singularTest, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_one, Fin.sum_univ_two] at h
