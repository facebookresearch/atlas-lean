/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.FiniteDimensional.DirectSumDimension

namespace MathlibExtTest.LinearAlgebra.FiniteDimensional.DirectSumDimension

open Module Submodule

-- A direct sum of lines has one dimension per summand, whether or not it spans the ambient space.
example {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype ι]
    (U : ι → Submodule K V) [∀ i, FiniteDimensional K (U i)] (h : iSupIndep U)
    (hd : ∀ i, finrank K (U i) = 1) : finrank K ↥(⨆ i, U i) = Fintype.card ι := by
  rw [(iSupIndep_iff_finrank_iSup_eq_sum U).mp h]
  simp [hd]

-- Two copies of the same nonzero line do not form a direct sum.
example : ¬ iSupIndep (fun _ : Fin 2 ↦ (⊤ : Submodule ℚ ℚ)) := by
  rw [iSupIndep_iff_finrank_iSup_eq_sum, iSup_const]
  simp

-- The ambient function space need not be finite-dimensional.
example (U : Submodule ℚ (ℕ → ℚ)) [FiniteDimensional ℚ U] :
    iSupIndep (fun _ : Fin 1 ↦ U) := by
  rw [iSupIndep_iff_finrank_iSup_eq_sum, iSup_const]
  simp

end MathlibExtTest.LinearAlgebra.FiniteDimensional.DirectSumDimension
