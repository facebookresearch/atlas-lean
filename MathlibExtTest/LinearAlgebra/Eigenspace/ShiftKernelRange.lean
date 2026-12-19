/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Complex.Polynomial.Basic
import MathlibExt.LinearAlgebra.Eigenspace.ShiftKernelRange

namespace MathlibExtTest.LinearAlgebra.Eigenspace.ShiftKernelRange

open Module LinearMap

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (T : End ℂ V)

-- At the zero shift this recovers complementarity of the original kernel and range.
example (b : Basis (Fin (finrank ℂ V)) ℂ V) (μ : Fin (finrank ℂ V) → ℂ)
    (hb : ∀ i, T.HasEigenvector (μ i) (b i)) : IsCompl T.ker T.range := by
  simpa using T.exists_eigenbasis_iff_forall_isCompl_ker_range_sub_smul.mp ⟨b, μ, hb⟩ 0

-- For a scalar operator each shift is either zero or a nonzero scalar times the identity.
example (c : ℂ) : ∃ (b : Basis (Fin (finrank ℂ V)) ℂ V) (μ : Fin (finrank ℂ V) → ℂ),
    ∀ i, (c • (1 : End ℂ V)).HasEigenvector (μ i) (b i) := by
  apply (c • (1 : End ℂ V)).exists_eigenbasis_iff_forall_isCompl_ker_range_sub_smul.mpr
  intro a
  by_cases h : c = a
  · simpa [h] using (isCompl_top_bot : IsCompl (⊤ : Submodule ℂ V) ⊥)
  · rw [← sub_smul, ker_smul _ _ (sub_ne_zero.mpr h), range_smul _ _ (sub_ne_zero.mpr h)]
    change IsCompl (ker (LinearMap.id : V →ₗ[ℂ] V)) (range LinearMap.id)
    simpa only [ker_id, range_id] using (isCompl_bot_top : IsCompl (⊥ : Submodule ℂ V) ⊤)

end MathlibExtTest.LinearAlgebra.Eigenspace.ShiftKernelRange
