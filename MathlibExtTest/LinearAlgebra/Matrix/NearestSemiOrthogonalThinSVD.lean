/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.NearestSemiOrthogonalThinSVD

open Matrix
open WantedExt.LinearAlgebra.NearestSemiOrthogonalWanted

namespace MathlibExtTest.LinearAlgebra.Matrix.NearestSemiOrthogonalThinSVD

private abbrev I₁ : Matrix (Fin 1) (Fin 1) ℝ := 1

/-- The `1 × 1` zero matrix has the thin decomposition with identity factors and weight zero. -/
private theorem zero_isThinSVD :
    IsThinSVD (0 : Matrix (Fin 1) (Fin 1) ℝ) I₁ I₁ (fun _ => 0) := by
  refine ⟨by simp, by simp, fun _ => le_rfl, ?_⟩
  simp

/-- For the `1 × 1` zero matrix, of deficient rank, the identity is a nearest semi-orthogonal
matrix, but the nearest semi-orthogonal matrix is not unique. -/
example : (0 : Matrix (Fin 1) (Fin 1) ℝ).IsNearestSemiOrthogonal 1 ∧
    ¬ ∃! A : Matrix (Fin 1) (Fin 1) ℝ, (0 : Matrix (Fin 1) (Fin 1) ℝ).IsNearestSemiOrthogonal A := by
  obtain ⟨-, hsvd, huniq, -⟩ := nearest_semi_orthogonal (0 : Matrix (Fin 1) (Fin 1) ℝ)
  obtain ⟨-, hnear, -⟩ := hsvd I₁ I₁ (fun _ => 0) zero_isThinSVD
  refine ⟨by simpa using hnear, fun h => ?_⟩
  have hrank := huniq.mp h
  simp at hrank

end MathlibExtTest.LinearAlgebra.Matrix.NearestSemiOrthogonalThinSVD
