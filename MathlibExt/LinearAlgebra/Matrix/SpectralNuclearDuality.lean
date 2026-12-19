/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Linear minimization over the spectral norm ball

The real Frobenius pairing is the trace of the transpose of the first matrix times
the second matrix. The ball below uses Mathlib's Euclidean operator norm, not the
Frobenius norm. We record its linear minimizers and prove the zero-radius and
zero-objective cases without invoking singular value decomposition.

## References

* T. Pethick et al., *Training Deep Learning Models with Norm-Constrained LMOs*, ICML 2025,
  [arXiv:2502.07529v2](https://arxiv.org/abs/2502.07529v2), equation (2) and Table 1.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.LinearAlgebra.SpectralNuclearDuality

open Matrix
open scoped Matrix.Norms.L2Operator

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The Frobenius pairing of two real matrices of the same shape, `tr (Gᵀ * T)`. -/
def frobeniusPairing (G T : Matrix m n ℝ) : ℝ := Matrix.trace (Gᵀ * T)

/-- The trace formula for the Frobenius pairing sums the entrywise products. -/
theorem frobeniusPairing_eq_sum (G T : Matrix m n ℝ) :
    frobeniusPairing G T = ∑ i, ∑ j, G i j * T i j := by
  simp only [frobeniusPairing, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply]
  exact Finset.sum_comm

/-- Pairing with the zero objective gives zero. -/
@[simp] theorem frobeniusPairing_zero_left (T : Matrix m n ℝ) :
    frobeniusPairing 0 T = 0 := by simp [frobeniusPairing]

/-- Pairing a matrix with the zero test matrix gives zero. -/
@[simp] theorem frobeniusPairing_zero_right (G : Matrix m n ℝ) :
    frobeniusPairing G 0 = 0 := by simp [frobeniusPairing]

variable [DecidableEq n]

/-- The closed ball of radius `ρ` in the Euclidean operator norm on matrices. -/
noncomputable def spectralBall (m n : Type*) [Fintype m] [Fintype n] [DecidableEq n]
    (ρ : ℝ) : Set (Matrix m n ℝ) :=
  {T | ‖T‖ ≤ ρ}

/-- Membership in the spectral norm ball is the closed operator norm inequality. -/
@[simp] theorem mem_spectralBall {ρ : ℝ} {T : Matrix m n ℝ} :
    T ∈ spectralBall m n ρ ↔ ‖T‖ ≤ ρ := Iff.rfl

/-- The spectral norm ball of radius zero consists only of the zero matrix. -/
@[simp] theorem spectralBall_zero : spectralBall m n 0 = {0} := by
  ext T
  simp

/-- Feasible matrices minimizing the linear function `T ↦ frobeniusPairing G T` over the
spectral norm ball. -/
noncomputable def spectralMinimizers (G : Matrix m n ℝ) (ρ : ℝ) : Set (Matrix m n ℝ) :=
  {T | T ∈ spectralBall m n ρ ∧
    ∀ S ∈ spectralBall m n ρ, frobeniusPairing G T ≤ frobeniusPairing G S}

/-- For radius zero, the zero matrix is the only linear minimizer for every objective. -/
@[simp] theorem spectralMinimizers_zero_radius (G : Matrix m n ℝ) :
    spectralMinimizers G 0 = {0} := by
  ext T
  simp only [spectralMinimizers, spectralBall_zero, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · exact And.left
  · rintro rfl
    refine ⟨rfl, ?_⟩
    rintro S rfl
    exact le_rfl

/-- For a zero objective, every feasible matrix minimizes the pairing. -/
@[simp] theorem spectralMinimizers_zero_objective (ρ : ℝ) :
    spectralMinimizers (0 : Matrix m n ℝ) ρ = spectralBall m n ρ := by
  ext T
  simp [spectralMinimizers]

end MathlibExt.LinearAlgebra.SpectralNuclearDuality
