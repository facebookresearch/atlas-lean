/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.TransposeSolvable
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for transposed linear-system solvability
-/

namespace MathlibExtTest.LinearAlgebra.TransposeSolvable

open MathlibExt.LinearAlgebra.TransposeSolvable Matrix

private def twoStateMatrix : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 1; 1, -1]

private noncomputable def forcing : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![2, -2]

/-- The antisymmetric forcing is orthogonal to the constant kernel and hence lies in the range
of the transpose. -/
example : ∃ ζ : EuclideanSpace ℝ (Fin 2),
    Matrix.toEuclideanLin twoStateMatrixᵀ ζ = forcing := by
  apply exists_transpose_mulVec_eq
  intro w hw
  rw [kerOf, LinearMap.mem_ker] at hw
  have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) hw
  rw [PiLp.inner_apply]
  simp [twoStateMatrix, forcing, Matrix.toEuclideanLin, Matrix.toLpLin,
    dotProduct, Fin.sum_univ_two] at h0 ⊢
  linarith

/-- The uniqueness helper recognizes that two solutions differ by a transposed-kernel vector. -/
example (v ζ ξ : EuclideanSpace ℝ (Fin 2))
    (hζ : Matrix.toEuclideanLin twoStateMatrixᵀ ζ = v)
    (hξ : Matrix.toEuclideanLin twoStateMatrixᵀ ξ = v) :
    ξ - ζ ∈ LinearMap.ker (Matrix.toEuclideanLin twoStateMatrixᵀ) :=
  sub_mem_ker_of_transpose_mulVec_eq twoStateMatrix v ζ ξ hζ hξ

end MathlibExtTest.LinearAlgebra.TransposeSolvable
