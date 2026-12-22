/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Fourier.DiscreteSine

/-! # Boundary and inverse checks for the finite sine transform -/

open DiscreteSine Matrix

example (x : Fin 0 → ℝ) : difference x 0 = 0 := by simp [difference, Fin.snoc_zero]

example (a b : ℝ) : difference ![a, b] 1 = b - a := by rfl

example {n : ℕ} (x : Fin n → ℝ) : matrix n *ᵥ (matrix n *ᵥ x) = x := by
  rw [Matrix.mulVec_mulVec, matrix_mul_self, Matrix.one_mulVec]
