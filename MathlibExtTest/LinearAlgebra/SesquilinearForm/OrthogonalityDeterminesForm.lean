/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.SesquilinearForm.OrthogonalityDeterminesForm

open RCLike

namespace MathlibExtTest.LinearAlgebra.SesquilinearForm.OrthogonalityDeterminesForm

variable {K V : Type*} [RCLike K] [AddCommGroup V] [Module K V]
  (A B : V →ₗ⋆[K] V →ₗ[K] K) (hA : A.IsSymm) (hB : B.IsSymm)
  (pA : ∀ x : V, x ≠ 0 → 0 < re (A x x)) (pB : ∀ x : V, x ≠ 0 → 0 < re (B x x))

-- Axler's bidirectional hypothesis gives a positive multiple of the whole form.
example (h : ∀ x y, A x y = 0 ↔ B x y = 0) : ∃ c : ℝ, 0 < c ∧ A = (c : K) • B := by
  obtain ⟨c, hc, hAB⟩ := A.exists_pos_mul_of_orthogonality_imp B hA hB pA pB
    (fun x y ↦ (h x y).mpr)
  exact ⟨c, hc, LinearMap.ext₂ hAB⟩

-- Agreement at a single nonzero vector fixes the overall normalization.
example (ho : ∀ x y, B x y = 0 → A x y = 0) (u : V) (hu : u ≠ 0) (hn : A u u = B u u) :
    A = B := by
  obtain ⟨c, _, hAB⟩ := A.exists_pos_mul_of_orthogonality_imp B hA hB pA pB ho
  have hne : B u u ≠ 0 := fun hz ↦ (pB u hu).ne' (by rw [hz, map_zero])
  have h1 : (c : K) = 1 := mul_right_cancel₀ hne (by rw [← hAB, hn, one_mul])
  ext x y
  rw [hAB, h1, one_mul]

end MathlibExtTest.LinearAlgebra.SesquilinearForm.OrthogonalityDeterminesForm
