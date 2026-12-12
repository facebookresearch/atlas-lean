/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.AugmentedSystem

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

-- With no noise the singular value vanishes, even when the design lacks full column rank.
example {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (fromCols A (replicateCol Unit (A.toEuclideanLin x))).toEuclideanLin.singularValues n = 0 := by
  let b := A.toEuclideanLin x
  have h := singularValues_augmented_le_of_mem_range A A b b ⟨x, rfl⟩
  exact le_antisymm (by simpa [b] using h.1.trans h.2) (LinearMap.singularValues_nonneg _ _)

-- Boundary: an inconsistent system can nevertheless have a zero test statistic when m ≤ n.
example (A : Matrix (Fin 1) (Fin 2) ℝ) (b : EuclideanSpace ℝ (Fin 1)) :
    (fromCols A (replicateCol Unit b)).toEuclideanLin.singularValues 2 = 0 := by
  apply LinearMap.singularValues_eq_zero_iff_le_finrank_range.mpr
  exact (Submodule.finrank_le _).trans (by simp)
