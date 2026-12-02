/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Statistics.PCA

/-!
# Double centering of squared Euclidean distances

Multiplication by the centering matrix subtracts the column means. Double centering a squared
Euclidean distance matrix therefore gives the Gram matrix of the centered observations.
-/

public section

namespace Matrix.GeneralizedMatrixDecomposition

variable {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ}

/-- The sample-centering matrix is `J = Iₙ − n⁻¹ 𝟙𝟙ᵀ`, where `𝟙` is the all-ones column.
At `n = 0` it is the identity matrix on the zero-dimensional space. -/
@[expose]
noncomputable def centeringMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - (n : ℝ)⁻¹ • of (fun _ _ ↦ 1)

/-- For a real data matrix `X`, the squared distance between rows `i,j` is
`Δᵢⱼ = ∑ₖ (Xᵢₖ − Xⱼₖ)²`. -/
@[expose]
noncomputable def sqEuclideanDistMatrix (X : Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  of fun i j ↦ ∑ k, (X i k - X j k) ^ 2

private theorem centering_mul (X : Matrix (Fin n) (Fin p) ℝ) (i j) :
    (centeringMatrix n * X) i j = X i j - (n : ℝ)⁻¹ * ∑ k, X k j := by
  rw [centeringMatrix, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
  simp [Matrix.mul_apply]

/-- For every real `n × p` matrix `X`, PCA column centering is `center X = J X`, where
`J = Iₙ − n⁻¹ 𝟙𝟙ᵀ`: entry `(i,j)` is `Xᵢⱼ − n⁻¹ ∑ₖ Xₖⱼ`. This includes `n = 0`. -/
theorem center_eq_centeringMatrix_mul (X : Matrix (Fin n) (Fin p) ℝ) :
    MathlibExt.Probability.Statistics.PCA.center X = centeringMatrix n * X := by
  ext i j
  simp only [MathlibExt.Probability.Statistics.PCA.center, of_apply,
    MathlibExt.Probability.Statistics.PCA.colMean, centering_mul, div_eq_inv_mul]

private theorem centering_transpose (n : ℕ) : (centeringMatrix n)ᵀ = centeringMatrix n := by
  rw [centeringMatrix, transpose_sub, transpose_one, transpose_smul]
  rfl

private theorem center_const (x : Fin n → ℝ) :
    centeringMatrix n * of (fun _ j ↦ x j) = 0 := by
  ext i j
  simp [centering_mul, nsmul_eq_mul, Nat.ne_of_gt (Fin.pos i)]

/-- For any real `n × p` matrix `X`, let `Δᵢⱼ = ∑ₖ (Xᵢₖ − Xⱼₖ)²` and
`J = Iₙ − n⁻¹ 𝟙𝟙ᵀ`. Then `−½ J Δ J = (J X)(J X)ᵀ`, also for `n = 0`. -/
theorem double_center_sqEuclideanDist (X : Matrix (Fin n) (Fin p) ℝ) :
    (-(1 / 2 : ℝ)) • (centeringMatrix n * sqEuclideanDistMatrix X * centeringMatrix n) =
      (centeringMatrix n * X) * (centeringMatrix n * X)ᵀ := by
  let J := centeringMatrix n
  let B : Matrix (Fin n) (Fin n) ℝ := of fun _ j ↦ ∑ k, X j k ^ 2
  have hB : J * B = 0 := center_const _
  have ht : Bᵀ * J = 0 := by
    simpa only [transpose_mul, centering_transpose, transpose_zero, J] using congrArg transpose hB
  have hd : sqEuclideanDistMatrix X = B + Bᵀ - (2 : ℝ) • (X * Xᵀ) := by
    ext i j
    change (∑ k, (X i k - X j k) ^ 2) = (∑ k, X j k ^ 2) + (∑ k, X i k ^ 2) -
      2 * (∑ k, X i k * X j k)
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  change _ • (J * _ * J) = (J * X) * (J * X)ᵀ
  rw [hd, Matrix.mul_sub, Matrix.mul_add, hB, zero_add, Matrix.sub_mul, Matrix.mul_assoc J Bᵀ,
    ht, Matrix.mul_zero, zero_sub, Matrix.mul_smul, Matrix.smul_mul, smul_neg, smul_smul,
    transpose_mul, centering_transpose]
  norm_num [Matrix.mul_assoc, J]

/-- If every column of a real `n × p` matrix `X` sums to zero, let `Δᵢⱼ = ∑ₖ (Xᵢₖ − Xⱼₖ)²`
and `J = Iₙ − n⁻¹ 𝟙𝟙ᵀ`. Then `−½ J Δ J = X Xᵀ`, including for `n = 0`. -/
theorem double_center_sqEuclideanDist_of_centered (hc : ∀ k, ∑ i, X i k = 0) :
    (-(1 / 2 : ℝ)) • (centeringMatrix n * sqEuclideanDistMatrix X * centeringMatrix n) =
      X * Xᵀ := by
  have h : centeringMatrix n * X = X := by ext i j; simp [centering_mul, hc]
  rw [double_center_sqEuclideanDist, h]

end Matrix.GeneralizedMatrixDecomposition
