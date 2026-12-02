/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Normed.Affine.MazurUlam

/-!
# Tests for Mazur–Ulam for similarities
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Normed.Affine.MazurUlam

-- The map `x ↦ 1 + 3 x` of `ℝ` scales distances by `3`, so it is `1 + 3 φ x` for a linear isometry
-- `φ` of `ℝ`; here `φ 1 = 1`.
example : ∃ φ : ℝ ≃ₗᵢ[ℝ] ℝ, ∀ x : ℝ, 1 + 3 * x = 1 + 3 • φ x ∧ φ 1 = 1 := by
  obtain ⟨φ, hφ⟩ := exists_linearIsometryEquiv_of_dist_eq_mul (fun x : ℝ => 1 + 3 * x)
    (fun y => ⟨(y - 1) / 3, by ring⟩) 3 (by norm_num) fun x y => by
      rw [Real.dist_eq, Real.dist_eq, show 1 + 3 * x - (1 + 3 * y) = 3 * (x - y) by ring, abs_mul]
      norm_num
  refine ⟨φ, fun x => ⟨by simpa using hφ x, ?_⟩⟩
  have h := hφ 1
  simp only [mul_one, mul_zero, add_zero, smul_eq_mul] at h
  linarith

-- A surjective similarity between two real normed spaces is affine.
example {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (g : E → F) (hg : Function.Surjective g) (s : ℝ) (hs : 0 < s)
    (hd : ∀ x y, dist (g x) (g y) = s * dist x y) :
    ∃ φ : E ≃ₗᵢ[ℝ] F, ∀ x, g x = g 0 + s • φ x :=
  exists_linearIsometryEquiv_of_dist_eq_mul g hg s hs hd

end MathlibExtTest.Analysis.Normed.Affine.MazurUlam
