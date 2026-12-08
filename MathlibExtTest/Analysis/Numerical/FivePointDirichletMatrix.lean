/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.FivePointDirichletMatrix
import Mathlib.Tactic.NormNum

open MathlibExt.Analysis.Numerical.FivePointLaplacian

-- At N = 2 there is one interior vertex, with diagonal entry -4 / (1/2)^2.
example : ∃ e : Fin 1 ≃ ↥(interiorMesh 2),
    fivePointLaplacian 2 (fun q => if q.val = (e 0).val then 1 else 0) (e 0) = -16 := by
  classical
  obtain ⟨e, he, _⟩ := exists_rowMajor_dirichletMatrix 2 (by decide)
  refine ⟨e, ?_⟩
  have hp : (e 0).val = (1, 1) := he 0
  rw [fivePointLaplacian_apply]
  norm_num [hp, Prod.mk.injEq]

-- With two interior columns, the first coordinate changes fastest.
example : ∃ e : Fin 4 ≃ ↥(interiorMesh 3), (e 1).val = (2, 1) ∧ (e 2).val = (1, 2) := by
  obtain ⟨e, he, _⟩ := exists_rowMajor_dirichletMatrix 3 (by decide)
  exact ⟨e, he 1, he 2⟩

-- Consecutive linear indices in different rows are not neighbors across the wrap.
example : ∃ e : Fin 4 ≃ ↥(interiorMesh 3),
    fivePointLaplacian 3 (fun q => if q.val = (e 2).val then 1 else 0) (e 1) = 0 := by
  classical
  obtain ⟨e, he, _⟩ := exists_rowMajor_dirichletMatrix 3 (by decide)
  refine ⟨e, ?_⟩
  have hi : (e 1).val = (2, 1) := he 1
  have hj : (e 2).val = (1, 2) := he 2
  rw [fivePointLaplacian_apply]
  norm_num [hi, hj, Prod.mk.injEq]
