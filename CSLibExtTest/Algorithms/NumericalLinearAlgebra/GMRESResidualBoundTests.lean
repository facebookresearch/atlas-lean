/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.NumericalLinearAlgebra.GMRESResidualBound

open Matrix Polynomial Cslib.Algorithms.NumericalLinearAlgebra.GMRES
open scoped Matrix.Norms.L2Operator

namespace CSLibExtTest.Algorithms.NumericalLinearAlgebra.GMRES

/-- On the identity matrix the degree-one minimum is exactly zero, and every first iterate
solves the system. The complex minimization and the residual estimate use the same factor. -/
example (b x₀ x : Fin 2 → ℝ) (hx : IsGMRESIterate (1 : Matrix (Fin 2) (Fin 2) ℝ) b x₀ 1 x) :
    spectralPolynomialFactor (fun _ : Fin 2 => 1) 1 = 0 ∧ x = b := by
  let V : (Matrix (Fin 2) (Fin 2) ℂ)ˣ := 1
  have hA : (1 : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofRealHom =
      (V : Matrix (Fin 2) (Fin 2) ℂ) * diagonal (fun _ : Fin 2 => 1) *
        (↑V⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) := by
    change Complex.ofRealHom.mapMatrix 1 = _
    simp [V, Matrix.diagonal_one]
  obtain ⟨⟨p, -, -, hp⟩, hcomplex, hres, -⟩ :=
    gmres_residual_bound_diagonalizable hx V (fun _ => 1) hA
  have hdeg : ((1 : ℂ[X]) - X).natDegree ≤ 1 := by
    simpa using natDegree_sub_le (1 : ℂ[X]) X
  have hzero : spectralPolynomialFactor (fun _ : Fin 2 => 1) 1 = 0 :=
    le_antisymm (by simpa using hcomplex (1 - X) hdeg (by simp)) (hp ▸ norm_nonneg _)
  refine ⟨hzero, ?_⟩
  rw [hzero, mul_zero, zero_mul, norm_le_zero_iff, WithLp.toLp_eq_zero, Matrix.one_mulVec,
    sub_eq_zero] at hres
  exact hres.symm

/-- The eigenvalue zero prevents a factor below one, even if higher degree is allowed. -/
example (b x₀ x : Fin 1 → ℝ) (hx : IsGMRESIterate (0 : Matrix (Fin 1) (Fin 1) ℝ) b x₀ 5 x) :
    spectralPolynomialFactor (fun _ : Fin 1 => 0) 5 = 1 := by
  let V : (Matrix (Fin 1) (Fin 1) ℂ)ˣ := 1
  have hA : (0 : Matrix (Fin 1) (Fin 1) ℝ).map Complex.ofRealHom =
      (V : Matrix (Fin 1) (Fin 1) ℂ) * diagonal (fun _ : Fin 1 => 0) *
        (↑V⁻¹ : Matrix (Fin 1) (Fin 1) ℂ) := by
    change Complex.ofRealHom.mapMatrix 0 = _
    simp [V]
  obtain ⟨⟨p, -, hp0, hp⟩, -⟩ :=
    gmres_residual_bound_diagonalizable hx V (fun _ => 0) hA
  rw [← hp]
  simp only [← Complex.ofRealHom.map_zero, eval_map_apply, hp0, map_one]
  change ‖(1 : Fin 1 → ℂ)‖ = 1
  exact norm_one

/-- A zero-dimensional system still admits the normal-matrix specialization. -/
example (A : Matrix (Fin 0) (Fin 0) ℝ) (b x₀ x : Fin 0 → ℝ)
    (hx : IsGMRESIterate A b x₀ 0 x) :
    ∃ e : Fin 0 → ℂ, ‖(WithLp.toLp 2 (b - A *ᵥ x) : EuclideanSpace ℝ (Fin 0))‖ ≤
      spectralPolynomialFactor e 0 *
        ‖(WithLp.toLp 2 (b - A *ᵥ x₀) : EuclideanSpace ℝ (Fin 0))‖ := by
  have h : IsStarNormal (A.map Complex.ofRealHom) := ⟨Subsingleton.elim _ _⟩
  obtain ⟨_, e, _, he⟩ := gmres_residual_bound_normal hx h
  exact ⟨e, he⟩

end CSLibExtTest.Algorithms.NumericalLinearAlgebra.GMRES
