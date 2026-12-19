/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Distributions.GaussianMLE
public import MathlibExt.Probability.Statistics.GeneralizedLeastSquaresBridge

/-!
# Gaussian likelihood and generalized least squares

For a Gaussian observation with known offset and known positive definite covariance, a
full-column-rank design gives a unique maximum of the density over the regression coefficients.
The proof uses the normal equations to split off a strictly positive squared displacement.
-/

@[expose] public section

open Matrix WithLp MetaMathlibExt
open MathlibExt.Probability.Statistics.GeneralizedLeastSquares
open MathlibExt.Probability.Statistics.GeneralizedLeastSquaresBridge

namespace MathlibExt.Probability.Statistics.GeneralizedLeastSquares

/-- For finite observation and coefficient sets, let `X` be a real matrix with linearly
independent columns, `V` a positive definite covariance, `c` a known offset and `y` an
observation. The Gaussian density at `y` with mean `c + X b` and covariance `V` is strictly
smaller at every `b ≠ (Xᵀ V⁻¹ X)⁻¹ Xᵀ V⁻¹ (y - c)` than at that GLS estimate.

Sources: Derived here from the multivariate normal density and the GLS normal equations;
A. C. Aitken, Proc. Roy. Soc. Edinburgh 55 (1936), 42–48. -/
theorem gaussianPDF_lt_at_glsEstimator {n p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] (X : Matrix n p ℝ) {V : Matrix n n ℝ} (hV : V.PosDef)
    (hX : LinearIndependent ℝ X.col) (c y : n → ℝ) {b : p → ℝ}
    (hb : b ≠ glsEstimator X V (y - c)) :
    multivariateGaussianPDFReal (toLp 2 (c + X *ᵥ b)) V (toLp 2 y) <
      multivariateGaussianPDFReal (toLp 2 (c + X *ᵥ glsEstimator X V (y - c))) V (toLp 2 y) := by
  let f := glsEstimator X V (y - c)
  let r := (y - c) - X *ᵥ f
  let d := X *ᵥ (f - b)
  let G := Xᵀ * V⁻¹ * X
  have hG : IsUnit G.det := (isUnit_iff_isUnit_det _).mp
    (isUnit_XtVinvX_of_linearIndependent X V hV hX)
  have hn : (Xᵀ * V⁻¹) *ᵥ r = 0 := by
    change (Xᵀ * V⁻¹) *ᵥ ((y - c) - X *ᵥ f) = 0
    rw [mulVec_sub, mulVec_mulVec]
    change _ - G *ᵥ ((G⁻¹ * Xᵀ * V⁻¹) *ᵥ (y - c)) = 0
    rw [mulVec_mulVec, ← Matrix.mul_assoc G, ← Matrix.mul_assoc G,
      Matrix.mul_nonsing_inv _ hG, Matrix.one_mul, sub_self]
  have hcross : (V⁻¹ *ᵥ r) ⬝ᵥ d = 0 := by
    change _ ⬝ᵥ (X *ᵥ (f - b)) = 0
    rw [← dotProduct_transpose_mulVec, mulVec_mulVec, hn, dotProduct_zero]
  have ht : (V⁻¹)ᵀ = V⁻¹ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hV.inv.isHermitian.eq
  have hrd : r ⬝ᵥ V⁻¹ *ᵥ d = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, ht, hcross]
  have hdr : d ⬝ᵥ V⁻¹ *ᵥ r = 0 := (dotProduct_comm _ _).trans hcross
  have hd : d ≠ 0 := by
    intro h
    have hz : X *ᵥ (f - b) = X *ᵥ 0 := h.trans (mulVec_zero X).symm
    exact hb (sub_eq_zero.mp (Matrix.mulVec_injective_iff.mpr hX hz)).symm
  have hpos : 0 < d ⬝ᵥ V⁻¹ *ᵥ d := by simpa using hV.inv.dotProduct_mulVec_pos hd
  have hsplit : y - (c + X *ᵥ b) = r + d := by dsimp [r, d]; rw [mulVec_sub]; abel
  have hfit : y - (c + X *ᵥ f) = r := by dsimp [r]; abel
  apply (Real.log_lt_log_iff (multivariateGaussianPDFReal_pos _ hV _)
    (multivariateGaussianPDFReal_pos _ hV _)).mp
  rw [log_multivariateGaussianPDFReal _ hV, log_multivariateGaussianPDFReal _ hV]
  change _ - (y - (c + X *ᵥ b)) ⬝ᵥ V⁻¹ *ᵥ (y - (c + X *ᵥ b)) / 2 <
    _ - (y - (c + X *ᵥ f)) ⬝ᵥ V⁻¹ *ᵥ (y - (c + X *ᵥ f)) / 2
  rw [hsplit, hfit, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hrd, hdr]
  linarith only [hpos]

end MathlibExt.Probability.Statistics.GeneralizedLeastSquares
