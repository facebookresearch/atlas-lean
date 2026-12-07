/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Matrix.Centering

/-!
# Double centering of squared Euclidean distances

Left multiplication by the centering matrix `Matrix.centering ι` subtracts the column means.
Double centering a squared Euclidean distance matrix therefore gives the Gram matrix of the
centered observations.
-/

public section

namespace Matrix

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- For a real data matrix `X : Matrix ι κ ℝ` with finite column index `κ`, the squared Euclidean
distance between rows `i` and `j` is `Δᵢⱼ = ∑ₖ (Xᵢₖ − Xⱼₖ)²`. -/
@[expose]
noncomputable def sqEuclideanDistMatrix [Fintype κ] (X : Matrix ι κ ℝ) : Matrix ι ι ℝ :=
  of fun i j ↦ ∑ k, (X i k - X j k) ^ 2

private theorem centering_mul_apply (X : Matrix ι κ ℝ) (i : ι) (j : κ) :
    (centering ι * X) i j = X i j - (∑ k, X k j) / Fintype.card ι := by
  have h := mul_centering_apply Xᵀ j i
  have hl : (Xᵀ * centering ι) j i = (centering ι * X) i j := by
    simpa only [transpose_mul, transpose_centering, transpose_transpose] using
      (transpose_apply (Xᵀ * centering ι) i j).symm
  simpa only [hl, transpose_apply] using h

private theorem centering_mul_rowConst (x : ι → ℝ) :
    centering ι * of (fun _ j ↦ x j) = 0 := by
  ext i j
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := by
    have : Nonempty ι := ⟨i⟩
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [centering_mul_apply, Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hcard]

/-- For any real matrix `X : Matrix ι κ ℝ` on finite index types `ι` (with decidable equality)
and `κ`, let `Δᵢⱼ = ∑ₖ (Xᵢₖ − Xⱼₖ)²` and `H = Matrix.centering ι = I − |ι|⁻¹ 𝟙𝟙ᵀ`.
Then `−½ H Δ H = (H X)(H X)ᵀ`, including when `ι` is empty. -/
theorem double_center_sqEuclideanDist [Fintype κ] (X : Matrix ι κ ℝ) :
    (-(1 / 2 : ℝ)) • (centering ι * sqEuclideanDistMatrix X * centering ι) =
      (centering ι * X) * (centering ι * X)ᵀ := by
  let H := centering ι
  let B : Matrix ι ι ℝ := of fun _ j ↦ ∑ k, X j k ^ 2
  have hB : H * B = 0 := centering_mul_rowConst _
  have ht : Bᵀ * H = 0 := by
    simpa only [transpose_mul, transpose_centering, transpose_zero, H] using congrArg transpose hB
  have hd : sqEuclideanDistMatrix X = B + Bᵀ - (2 : ℝ) • (X * Xᵀ) := by
    ext i j
    change (∑ k, (X i k - X j k) ^ 2) = (∑ k, X j k ^ 2) + (∑ k, X i k ^ 2) -
      2 * (∑ k, X i k * X j k)
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [sub_sq, add_comm (X j k ^ 2), add_sub_right_comm, mul_assoc]
  change _ • (H * _ * H) = (H * X) * (H * X)ᵀ
  rw [hd, Matrix.mul_sub, Matrix.mul_add, hB, zero_add, Matrix.sub_mul, Matrix.mul_assoc H Bᵀ,
    ht, Matrix.mul_zero, zero_sub, Matrix.mul_smul, Matrix.smul_mul, smul_neg, neg_smul, neg_neg,
    smul_smul, div_mul_cancel₀ (1 : ℝ) two_ne_zero, one_smul, transpose_mul, transpose_centering]
  simp only [Matrix.mul_assoc, H]

/-- If every column of a real matrix `X : Matrix ι κ ℝ` on finite index types `ι` (with decidable
equality) and `κ` sums to zero (`∀ k, ∑ i, X i k = 0`), then for `Δᵢⱼ = ∑ₖ (Xᵢₖ − Xⱼₖ)²` and
`H = Matrix.centering ι`, `−½ H Δ H = X Xᵀ`, including when `ι` is empty. -/
theorem double_center_sqEuclideanDist_of_centered [Fintype κ] {X : Matrix ι κ ℝ}
    (hc : ∀ k, ∑ i, X i k = 0) :
    (-(1 / 2 : ℝ)) • (centering ι * sqEuclideanDistMatrix X * centering ι) = X * Xᵀ := by
  have h : centering ι * X = X := by ext i j; simp [centering_mul_apply, hc]
  rw [double_center_sqEuclideanDist, h]

end Matrix
