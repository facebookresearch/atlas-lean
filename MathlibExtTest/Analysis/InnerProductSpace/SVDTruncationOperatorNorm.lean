/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.SVDTruncationOperatorNorm

open InnerProductSpace Module

namespace MathlibExtTest.Analysis.InnerProductSpace.SVDTruncationOperatorNorm

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  (T : E →ₗ[ℂ] F) {e : Fin 2 → E} {f : Fin 2 → F}
  (he : Orthonormal ℂ e) (hf : Orthonormal ℂ f) (hs : ∀ i : Fin 2, 0 < T.singularValues i)
  (hT : ∀ x, T x = ∑ i : Fin 2, ((T.singularValues i : ℂ) * inner ℂ (e i) x) • f i)

-- Retaining one term costs precisely the second value; a strict gap is not required.
example (h : T.singularValues 0 = T.singularValues 1) :
    let S := (T.singularValues 0 : ℂ) • (rankOne ℂ (f 0) (e 0)).toLinearMap
    finrank ℂ S.range = 1 ∧ ‖(T - S).toContinuousLinearMap‖ = T.singularValues 0 := by
  have cut : Finset.Iio (1 : Fin 2) = {0} := by decide
  have ht := T.finrank_range_and_opNorm_sub_svd_truncation he hf hs hT (1 : Fin 2)
  dsimp only at ht ⊢
  rw [cut, Finset.sum_singleton] at ht
  exact ⟨ht.1, ht.2.trans h.symm⟩

-- At k=0 the truncation is zero, so the error is the norm of the original map.
example : ‖T.toContinuousLinearMap‖ = T.singularValues 0 := by
  have cut : Finset.Iio (0 : Fin 2) = ∅ := by decide
  simpa [cut] using (T.finrank_range_and_opNorm_sub_svd_truncation he hf hs hT (0 : Fin 2)).2

end MathlibExtTest.Analysis.InnerProductSpace.SVDTruncationOperatorNorm
