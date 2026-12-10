/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.Conorm

/-!
# Tests for the co-norm of a real square matrix

The identity has co-norm `1`, the zero matrix has co-norm `0` in positive dimension, and
every matrix of dimension `0` has co-norm `0`.
-/

namespace MathlibExt.Matrix

example : conorm (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := conorm_one

example (M : Matrix (Fin 0) (Fin 0) ℝ) : conorm M = 0 := conorm_of_dim_zero M

example : conorm (0 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
  refine le_antisymm ?_ (conorm_nonneg _)
  simpa using conorm_le (0 : Matrix (Fin 2) (Fin 2) ℝ) (x := fun _ => 1) (by simp)

end MathlibExt.Matrix
