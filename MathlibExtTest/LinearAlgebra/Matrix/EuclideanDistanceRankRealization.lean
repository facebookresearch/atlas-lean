/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.EuclideanDistanceRankRealization
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Three-point tests for squared Euclidean distance matrices

The first triangle needs exactly two coordinates. The second array is symmetric,
nonnegative and zero on the diagonal, but has no Euclidean realization in any dimension.
-/

namespace Matrix.SqEuclideanDistExamples

/- Three points whose centroid is the origin. -/
private def trianglePoints : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; -1, -1]

/- The squared distances of the three points, listed independently of their coordinates. -/
private def triangleDist : Matrix (Fin 3) (Fin 3) ℝ := !![0, 2, 5; 2, 0, 5; 5, 5, 0]

private theorem trianglePoints_dist : sqEuclideanDistMatrix trianglePoints = triangleDist := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [sqEuclideanDistMatrix, trianglePoints, triangleDist, Fin.sum_univ_two]

private theorem triangleDist_isSymm : triangleDist.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem triangleDist_diag (i : Fin 3) : triangleDist i i = 0 := by
  fin_cases i <;> rfl

private theorem triangle_gram_factor :
    (-(1 / 2 : ℝ)) • (centering (Fin 3) * triangleDist * centering (Fin 3)) =
      trianglePoints * trianglePointsᵀ := by
  rw [← trianglePoints_dist]
  apply double_center_sqEuclideanDist_of_centered
  intro k
  fin_cases k <;> norm_num [trianglePoints, Fin.sum_univ_three]

private theorem triangle_gram_eq :
    (-(1 / 2 : ℝ)) • (centering (Fin 3) * triangleDist * centering (Fin 3)) =
      !![1, 0, -1; 0, 1, -1; -1, -1, 2] := by
  rw [triangle_gram_factor]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [trianglePoints, Matrix.mul_apply, Fin.sum_univ_two]

private theorem triangle_gram_posSemidef :
    ((-(1 / 2 : ℝ)) • (centering (Fin 3) * triangleDist * centering (Fin 3))).PosSemidef := by
  rw [triangle_gram_factor]
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    posSemidef_self_mul_conjTranspose trianglePoints

private theorem triangle_gram_rank :
    ((-(1 / 2 : ℝ)) • (centering (Fin 3) * triangleDist * centering (Fin 3))).rank = 2 := by
  rw [triangle_gram_factor, rank_self_mul_transpose]
  -- Restricting to the first two rows already gives the identity matrix.
  have h : trianglePoints.submatrix Fin.castSucc id = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  exact trianglePoints.rank_le_width.antisymm (by
    simpa only [h, rank_one, Fintype.card_fin] using
      trianglePoints.rank_submatrix_le Fin.castSucc id)

/- Candidate squared distances with side lengths `1, 1, 3`. -/
private def impossibleDist : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 9; 1, 0, 1; 9, 1, 0]

private theorem impossibleDist_isSymm : impossibleDist.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem impossibleDist_diag (i : Fin 3) : impossibleDist i i = 0 := by
  fin_cases i <;> rfl

private theorem impossibleDist_nonneg (i j : Fin 3) : 0 ≤ impossibleDist i j := by
  fin_cases i <;> fin_cases j <;> norm_num [impossibleDist]

private theorem impossibleDist_gram_not_posSemidef :
    ¬ ((-(1 / 2 : ℝ)) • (centering (Fin 3) * impossibleDist * centering (Fin 3))).PosSemidef := by
  let v : Fin 3 → ℝ := ![1, -2, 1]
  -- The entries of `v` sum to zero, so centering fixes it on either side.
  have hcv : centering (Fin 3) *ᵥ v = v := by
    funext i
    fin_cases i <;> norm_num [centering, mulVec, dotProduct, Fin.sum_univ_three, v, one_apply]
  have hvc : v ᵥ* centering (Fin 3) = v := by
    simpa only [← mulVec_transpose, transpose_centering] using hcv
  have hq : v ⬝ᵥ (impossibleDist *ᵥ v) = 10 := by
    norm_num [dotProduct, mulVec, Fin.sum_univ_three, impossibleDist, v]
  intro h
  have hn := h.dotProduct_mulVec_nonneg v
  rw [star_trivial, smul_mulVec, dotProduct_smul, ← mulVec_mulVec, hcv, ← mulVec_mulVec,
    dotProduct_mulVec, hvc, hq] at hn
  norm_num at hn

/- No finite list of real coordinates realizes this array of squared distances. -/
private theorem impossibleDist_not_realized {κ : Type*} [Fintype κ] (X : Matrix (Fin 3) κ ℝ) :
    sqEuclideanDistMatrix X ≠ impossibleDist := by
  intro h
  apply impossibleDist_gram_not_posSemidef
  rw [← h, double_center_sqEuclideanDist]
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    posSemidef_self_mul_conjTranspose (centering (Fin 3) * X)

/- The zero distance matrix is realized in dimension zero, even with no observations. -/
private theorem zeroDist_realized {ι : Type*} :
    sqEuclideanDistMatrix (0 : Matrix ι (Fin 0) ℝ) = 0 := by
  ext i j
  simp [sqEuclideanDistMatrix]

-- The centered Gram test distinguishes planar from collinear configurations, at every dimension.
private lemma realizable_triangle_iff (d : ℕ) :
    (∃ X : Matrix (Fin 3) (Fin d) ℝ, sqEuclideanDistMatrix X = triangleDist) ↔ 2 ≤ d := by
  have h := exists_sqEuclideanDistMatrix_iff triangleDist d triangleDist_isSymm triangleDist_diag
  dsimp only at h
  simpa only [triangle_gram_rank, and_iff_right triangle_gram_posSemidef] using h

example : ¬ ∃ X : Matrix (Fin 3) (Fin 1) ℝ, sqEuclideanDistMatrix X = triangleDist := by
  rw [realizable_triangle_iff]; decide

example : ∃ X : Matrix (Fin 3) (Fin 4) ℝ, sqEuclideanDistMatrix X = triangleDist :=
  (realizable_triangle_iff 4).mpr (by decide)

example (d : ℕ) : ¬ ∃ X : Matrix (Fin 3) (Fin d) ℝ, sqEuclideanDistMatrix X = impossibleDist := by
  have h := exists_sqEuclideanDistMatrix_iff impossibleDist d
    impossibleDist_isSymm impossibleDist_diag
  exact fun hX ↦ impossibleDist_gram_not_posSemidef (h.mp hX).1

end Matrix.SqEuclideanDistExamples
