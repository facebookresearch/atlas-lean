/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.SesquilinearForm.SharpNormComparison

open RCLike

namespace MathlibExtTest.LinearAlgebra.SesquilinearForm.SharpNormComparison

variable {𝕜 V : Type*} [RCLike 𝕜] [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
    [Nontrivial V] (A B : InnerProductSpace.Core 𝕜 V)

-- Taking square roots gives the positive comparison constant in Axler's exercise.
example : ∃ c : ℝ, 0 < c ∧ ∀ x, √(re (A.inner x x)) ≤ c * √(re (B.inner x x)) := by
  obtain ⟨m, hm, -, -, hbound⟩ := A.exists_greatest_generalized_eigenvalue_eq_iSup B
  refine ⟨√m, Real.sqrt_pos.mpr hm, fun x ↦ ?_⟩
  rw [← Real.sqrt_mul hm.le]
  exact Real.sqrt_le_sqrt (hbound x)

-- The sharp bound is attained by a nonzero generalized eigenvector. No smaller number works.
example : ∃ m : ℝ, (∀ x, re (A.inner x x) ≤ m * re (B.inner x x)) ∧
    ∀ t < m, ∃ x : V, t * re (B.inner x x) < re (A.inner x x) := by
  obtain ⟨m, -, hg, -, hbound⟩ := A.exists_greatest_generalized_eigenvalue_eq_iSup B
  obtain ⟨x, hx, he⟩ := hg.1
  refine ⟨m, hbound, fun t ht ↦ ⟨x, ?_⟩⟩
  let : NormedAddCommGroup V := B.toNormedAddCommGroup
  let : InnerProductSpace 𝕜 V := InnerProductSpace.ofCore B.toCore
  have hpos : 0 < re (B.inner x x) := (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜) x) ▸
    sq_pos_of_pos (norm_pos_iff.mpr hx)
  rw [he x, re_ofReal_mul]
  exact mul_lt_mul_of_pos_right ht hpos

end MathlibExtTest.LinearAlgebra.SesquilinearForm.SharpNormComparison
