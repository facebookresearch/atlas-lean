/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.AlgebraicCurvatureTensor.Dimension

/-!
# Tests for the dimension of the space of algebraic curvature tensors
-/

@[expose] public section

open AlgebraicCurvatureTensor

namespace MathlibExtTest.LinearAlgebra.AlgebraicCurvatureTensor.Dimension

-- In dimension 4 the algebraic curvature tensors form a space of dimension `16 · 15 / 12 = 20`.
example : Module.finrank ℝ (submodule (EuclideanSpace ℝ (Fin 4))) = 20 := by
  rw [finrank_submodule, finrank_euclideanSpace_fin]
  norm_num

-- The real-number form of the formula in dimension 5: `25 · 24 / 12 = 50`.
example : (Module.finrank ℝ (submodule (EuclideanSpace ℝ (Fin 5))) : ℝ) = 50 := by
  rw [finrank_submodule_real, finrank_euclideanSpace_fin]
  norm_num

-- The division-free form in dimension 6: `12 · finrank = 36 · 35`.
example : Module.finrank ℝ (submodule (EuclideanSpace ℝ (Fin 6))) * 12 = 36 * 35 := by
  rw [finrank_submodule_mul_twelve, finrank_euclideanSpace_fin]
  norm_num

-- Dimensions `2` and `3`.
example : Module.finrank ℝ (submodule (EuclideanSpace ℝ (Fin 2))) = 1 :=
  finrank_submodule_of_finrank_eq_two (finrank_euclideanSpace_fin)

example : Module.finrank ℝ (submodule (EuclideanSpace ℝ (Fin 3))) = 6 :=
  finrank_submodule_of_finrank_eq_three (finrank_euclideanSpace_fin)

-- Edge cases: on `ℝ` the space is zero-dimensional and every algebraic curvature tensor vanishes.
example : Module.finrank ℝ (submodule ℝ) = 0 :=
  finrank_submodule_of_finrank_le_one (by simp)

example {R : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ} (hR : IsAlgebraicCurvatureTensor R) : R = 0 :=
  hR.eq_zero_of_finrank_le_one (by simp)

-- The constant-curvature tensors lie in the subspace.
example (c : ℝ) : constantCurvature (V := EuclideanSpace ℝ (Fin 3)) c ∈ submodule _ :=
  mem_submodule.2 (isAlgebraicCurvatureTensor_constantCurvature c)

end MathlibExtTest.LinearAlgebra.AlgebraicCurvatureTensor.Dimension
