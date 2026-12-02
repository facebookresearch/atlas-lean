/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.Centering
public import MathlibExt.LinearAlgebra.Matrix.KyFanTrace

import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Matrix.Order

/-!
# Supervised principal component analysis

For real feature-by-observation data `X : p × n` and symmetric response `L : n × n`, let `H`
be the centering matrix and `Q = X H L H Xᵀ`. For `d ≤ p`, a leading `d`-frame of `Q` maximizes
`tr(Uᵀ Q U) / (n - 1)²` under `Uᵀ U = I_d`. For `2 ≤ n` and a positive semidefinite Gram matrix
`L`, this is empirical HSIC of the projected data and response. Symmetry alone suffices for
the signed optimization, not for that statistical interpretation.

* A. Gretton, O. Bousquet, A. Smola and B. Schölkopf, *Measuring Statistical Dependence with
  Hilbert-Schmidt Norms*, ALT 2005, LNCS **3734**, 63–77, doi:10.1007/11564089_7.
* E. Barshan, A. Ghodsi, Z. Azimifar and M. Zolghadri Jahromi, *Supervised principal component
  analysis: visualization, classification and regression on subspaces and submanifolds*,
  Pattern Recognition **44** (2011), 1357–1371, doi:10.1016/j.patcog.2010.12.015.
* Y. Hao et al., *Integrated analysis of multimodal single-cell data*, Cell **184** (2021),
  STAR Methods, “Supervised principal component analysis for multimodal data”,
  doi:10.1016/j.cell.2021.04.048.
-/

@[expose] public section

namespace Matrix.SupervisedPCA

variable {n p d : ℕ}

/-- For real `n × n` matrices `K, L`, the score is `tr(K H L H) / (n - 1)²`, where `H` is
the centering matrix. For `2 ≤ n` and positive semidefinite Gram matrices this is empirical HSIC.
Otherwise the score need not be nonnegative. It is zero for `n = 0` (empty trace) and `n = 1`
(totalized division by zero). -/
noncomputable def hsic (K L : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (1 / ((n : ℝ) - 1) ^ 2) * (K * Matrix.centering (Fin n) * L * Matrix.centering (Fin n)).trace

/-- For any real `p × n` data matrix `X` and `p × d` loading matrix `U`, the linear Gram
matrix of the projected observations is `K_U = (Uᵀ X)ᵀ (Uᵀ X)`. -/
noncomputable def linearKernel (X : Matrix (Fin p) (Fin n) ℝ) (U : Matrix (Fin p) (Fin d) ℝ) :=
  (Uᵀ * X)ᵀ * (Uᵀ * X)

/-- For any real `p × n` matrix `X` and `p × d` matrix `U`, `K_U = Xᵀ U Uᵀ X`. -/
theorem linearKernel_eq (X : Matrix (Fin p) (Fin n) ℝ) (U : Matrix (Fin p) (Fin d) ℝ) :
    linearKernel X U = Xᵀ * U * Uᵀ * X := by simp [linearKernel, Matrix.mul_assoc]

/-- For any real `p × n` matrix `X` and `n × n` matrix `L`, the `p × p` feature matrix is
`Q = X H L H Xᵀ`, where `H = I - n⁻¹ • J` and `J` is the `n × n` matrix of ones. -/
noncomputable def featureMatrix (X : Matrix (Fin p) (Fin n) ℝ) (L : Matrix (Fin n) (Fin n) ℝ) :=
  X * Matrix.centering (Fin n) * L * Matrix.centering (Fin n) * Xᵀ

/-- For any real `X : p × n`, `L : n × n` and `U : p × d`, the projected score is
`HSIC((Uᵀ X)ᵀ (Uᵀ X), L) = tr(Uᵀ Q U) / (n - 1)²`, where `Q = X H L H Xᵀ`.
No symmetry or orthonormality is needed. -/
theorem hsic_linearKernel (X : Matrix (Fin p) (Fin n) ℝ) (L : Matrix (Fin n) (Fin n) ℝ)
    (U : Matrix (Fin p) (Fin d) ℝ) :
    hsic (linearKernel X U) L = (1 / ((n : ℝ) - 1) ^ 2) * (Uᵀ * featureMatrix X L * U).trace := by
  unfold hsic
  rw [linearKernel_eq]
  congr 1
  let H := Matrix.centering (Fin n)
  calc _ = ((Xᵀ * U) * (Uᵀ * X * H * L * H)).trace := by simp only [H, Matrix.mul_assoc]
       _ = _ := by rw [trace_mul_comm]; simp only [featureMatrix, H, Matrix.mul_assoc]

private theorem featureMatrix_congruence (X : Matrix (Fin p) (Fin n) ℝ)
    (L : Matrix (Fin n) (Fin n) ℝ) :
    featureMatrix X L = (X * Matrix.centering (Fin n)) * L * (X * Matrix.centering (Fin n))ᴴ := by
  simp [featureMatrix, conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc]

/-- For any real `p × n` matrix `X` and symmetric real `n × n` matrix `L`, the feature
matrix `Q = X H L H Xᵀ` satisfies `Qᵀ = Q`. -/
theorem featureMatrix_isHermitian (X : Matrix (Fin p) (Fin n) ℝ) {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : L.IsHermitian) : (featureMatrix X L).IsHermitian := by
  rw [featureMatrix_congruence]
  exact isHermitian_mul_mul_conjTranspose _ hL

/-- For any real `p × n` matrix `X` and positive semidefinite real `n × n` matrix `L`,
the feature matrix `Q = X H L H Xᵀ` is positive semidefinite. -/
theorem featureMatrix_posSemidef (X : Matrix (Fin p) (Fin n) ℝ) {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : L.PosSemidef) : (featureMatrix X L).PosSemidef := by
  rw [featureMatrix_congruence]
  exact hL.mul_mul_conjTranspose_same _

open scoped MatrixOrder in
/-- For real positive semidefinite `n × n` matrices `K, L`, `0 ≤ tr(K H L H) / (n - 1)²`,
including the totalized values at `n = 0` and `n = 1`. -/
theorem hsic_nonneg {K L : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosSemidef) (hL : L.PosSemidef) :
    0 ≤ hsic K L := by
  obtain ⟨A, hA⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hK.nonneg
  have hk : K = linearKernel A (1 : Matrix (Fin n) (Fin n) ℝ) := by
    simpa [linearKernel, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hA
  rw [hk, hsic_linearKernel, transpose_one, Matrix.one_mul, Matrix.mul_one]
  exact mul_nonneg (by positivity) (featureMatrix_posSemidef A hL).trace_nonneg

/-- For any real `p × n` matrix `X` and identity supervision, `Qᵢⱼ = ∑ₖ (Xᵢₖ - μᵢ)(Xⱼₖ - μⱼ)`,
where `μᵢ = (∑ₗ Xᵢₗ) / n`. For `2 ≤ n` this is `(n - 1)` times the sample covariance entry. -/
theorem featureMatrix_one_apply (X : Matrix (Fin p) (Fin n) ℝ) (i j : Fin p) :
    featureMatrix X 1 i j = ∑ k, (X i k - (∑ l, X i l) / n) * (X j k - (∑ l, X j l) / n) := by
  rw [featureMatrix_congruence, Matrix.mul_one, conjTranspose_eq_transpose_of_trivial,
    Matrix.mul_apply]
  simp only [transpose_apply, Matrix.mul_centering_apply, Fintype.card_fin]

local notation:max "spec " h:arg => LinearMap.IsSymmetric.eigenvalues
  (isSymmetric_toEuclideanLin_iff.mpr h) finrank_euclideanSpace_fin

/-- For any real `p × n` matrix `X` and positive semidefinite real `n × n` matrix `L`, every
eigenvalue `λᵢ` of `Q = X H L H Xᵀ` satisfies `0 ≤ λᵢ` (`0 ≤ i < p`, nonincreasing order). -/
theorem featureMatrix_eigenvalue_nonneg (X : Matrix (Fin p) (Fin n) ℝ)
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : L.PosSemidef) (i : Fin p) :
    0 ≤ spec (featureMatrix_isHermitian X hL.isHermitian) i :=
  (isPositive_toEuclideanLin_iff.mpr (featureMatrix_posSemidef X hL)).nonneg_eigenvalues _ i

/-- For real `X : p × n`, symmetric real `L : n × n` and `d ≤ p`, let `V` be the leading
`d`-frame of `Q = X H L H Xᵀ`. Then `HSIC(K_V, L) = (∑_{j < d} λⱼ) / (n - 1)²`, counting the
eigenvalues of `Q` in nonincreasing order from zero. Division is totalized at `n = 1`. -/
theorem hsic_leadingFrame (X : Matrix (Fin p) (Fin n) ℝ) {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : L.IsHermitian) (hd : d ≤ p) :
    let hQ := featureMatrix_isHermitian X hL
    hsic (linearKernel X (hQ.leadingFrame hd)) L =
      (1 / ((n : ℝ) - 1) ^ 2) * ∑ j : Fin d, spec hQ (j.castLE hd) := by
  intro hQ
  rw [hsic_linearKernel, hQ.trace_leadingFrame]

/-- For real `X : p × n`, symmetric real `L : n × n` and `d ≤ p`, the greatest value of
`HSIC(K_U, L)` over real `p × d` frames with `Uᵀ U = I_d` is `(∑_{j < d} λⱼ) / (n - 1)²`,
where `λ₀ ≥ ⋯ ≥ λ_{p-1}` are the eigenvalues of `X H L H Xᵀ`, with multiplicity. This holds
at every sample size. For `2 ≤ n` and a positive semidefinite Gram matrix `L` it maximizes
empirical HSIC; for merely symmetric `L` even the maximum can be negative. -/
theorem isGreatest_hsic (X : Matrix (Fin p) (Fin n) ℝ) {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : L.IsHermitian) (hd : d ≤ p) :
    IsGreatest {z : ℝ | ∃ U : Matrix (Fin p) (Fin d) ℝ, Uᵀ * U = 1 ∧ hsic (linearKernel X U) L = z}
      ((1 / ((n : ℝ) - 1) ^ 2) *
        ∑ j : Fin d, spec (featureMatrix_isHermitian X hL) (j.castLE hd)) := by
  let hQ := featureMatrix_isHermitian X hL
  refine ⟨⟨hQ.leadingFrame hd, hQ.leadingFrame_orthonormal hd, hsic_leadingFrame X hL hd⟩, ?_⟩
  rintro z ⟨U, hU, rfl⟩
  rw [hsic_linearKernel]
  exact mul_le_mul_of_nonneg_left (hQ.trace_le_sum_eigenvalues hd hU) (by positivity)

end Matrix.SupervisedPCA
