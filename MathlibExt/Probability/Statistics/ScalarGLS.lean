/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Statistics.GeneralizedLeastSquares

/-!
# One-column generalized least squares

For a nonzero design column `a` there are two different minimizations: a scalar is fitted to
observations by weighted least squares, and a vector of calibrated weights is chosen to minimize
error variance. Completing the square gives the exact excess in each problem. The coefficient
row agrees with the one-column specialization of `GeneralizedLeastSquares.glsMatrix`.
-/

@[expose] public section

open Matrix

namespace MathlibExt.Probability.Statistics.ScalarGLS

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For a real square matrix `V` and a column `a` on a finite index set, the normalized precision
weights are `(aᵀ V⁻¹ a)⁻¹ V⁻¹ a`. Inverses of singular matrices and of zero are zero; the
statistical interpretation uses positive definite `V` and nonzero `a`.
Sources: Turley et al., Nature Genetics 50 (2018), doi:10.1038/s41588-017-0009-4, Online Methods,
“Theory”, solution of (2); the design column is arbitrary here. -/
noncomputable def weights (V : Matrix ι ι ℝ) (a : ι → ℝ) : ι → ℝ :=
  (a ⬝ᵥ V⁻¹ *ᵥ a)⁻¹ • (V⁻¹ *ᵥ a)

variable {V : Matrix ι ι ℝ} {a : ι → ℝ}

omit [DecidableEq ι] in
private theorem swap {W : Matrix ι ι ℝ} (hW : W.PosDef) (x y : ι → ℝ) :
    x ⬝ᵥ W *ᵥ y = y ⬝ᵥ W *ᵥ x := by
  have ht : Wᵀ = W := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hW.isHermitian.eq
  simpa only [ht] using dotProduct_transpose_mulVec W x y

/-- For a positive definite real covariance `V` on a finite index set, the weighted estimate
from observations `y` and design column `a` is `aᵀ V⁻¹ y / (aᵀ V⁻¹ a)` (zero for zero design).
Sources: Turley et al., Nature Genetics 50 (2018), doi:10.1038/s41588-017-0009-4, Online Methods,
“Theory”, solution of (2); the formula here allows an arbitrary design column. -/
theorem weights_dot (hV : V.PosDef) (a y : ι → ℝ) :
    weights V a ⬝ᵥ y = (a ⬝ᵥ V⁻¹ *ᵥ y) / (a ⬝ᵥ V⁻¹ *ᵥ a) := by
  rw [weights, smul_dotProduct, smul_eq_mul, dotProduct_comm (V⁻¹ *ᵥ a), swap hV.inv y a,
    div_eq_inv_mul]

/-- For a finite nonzero real design column `a` and positive definite covariance `V`, the
scalar information `aᵀ V⁻¹ a` is positive.
Sources: Turley et al., doi:10.1038/s41588-017-0009-4, Online Methods, “Theory”;
positivity of the denominator in (2) is derived here. -/
theorem information_pos (hV : V.PosDef) (ha : a ≠ 0) : 0 < a ⬝ᵥ V⁻¹ *ᵥ a := by
  simpa only [star_trivial] using hV.inv.dotProduct_mulVec_pos ha

/-- For a nonzero design `a` and positive definite real `V` on a finite set, the normalized
weights have unit response to the design: `wᵀ a = 1`.
Sources: Turley et al., Nature Genetics 50 (2018), doi:10.1038/s41588-017-0009-4, Online Methods,
“Theory”; derived here from the coefficient in the solution of (2). -/
theorem weights_dot_design (hV : V.PosDef) (ha : a ≠ 0) : weights V a ⬝ᵥ a = 1 := by
  rw [weights_dot hV, div_self (information_pos hV ha).ne']

/-- For positive definite real `V` and any finite design column `a`, fitting observations `y`
with the GLS matrix for the one-column design gives the normalized precision-weighted sum.
At zero design both sides are zero by the total inverse convention.
Sources: Turley et al., Nature Genetics 50 (2018), doi:10.1038/s41588-017-0009-4, Online Methods,
“Theory”, solution of (2); the identification with one-column GLS is derived here. -/
theorem glsMatrix_singleColumn (hV : V.PosDef) (a y : ι → ℝ) :
    (GeneralizedLeastSquares.glsMatrix (of fun i (_ : Fin 1) => a i) V *ᵥ y) 0 =
      weights V a ⬝ᵥ y := by
  let X : Matrix ι (Fin 1) ℝ := of fun i _ => a i
  have hg : (Xᵀ * V⁻¹ * X) 0 0 = a ⬝ᵥ V⁻¹ *ᵥ a := (dotProduct_mulVec a V⁻¹ a).symm
  change (GeneralizedLeastSquares.glsMatrix X V *ᵥ y) 0 = _
  rw [GeneralizedLeastSquares.glsMatrix, Matrix.inv_subsingleton, ← mulVec_mulVec,
    ← mulVec_mulVec, mulVec_diagonal, hg, Ring.inverse_eq_inv, weights_dot hV, div_eq_inv_mul]
  rfl

/-- For positive definite real `V`, nonzero `a` on a finite set and any weights `c` with
`cᵀ a = 1`, the excess of `cᵀ V c` over `(aᵀ V⁻¹ a)⁻¹` is exactly `(c-w)ᵀ V (c-w)`, where
`w = V⁻¹ a / (aᵀ V⁻¹ a)`. In particular the excess vanishes only at `w`.
Sources: Turley et al., Nature Genetics 50 (2018), doi:10.1038/s41588-017-0009-4, Online Methods,
“Theory”, sampling variance; the excess identity for calibrated weights is derived here. -/
theorem variance_gap (hV : V.PosDef) (ha : a ≠ 0) {c : ι → ℝ} (hc : c ⬝ᵥ a = 1) :
    c ⬝ᵥ V *ᵥ c - (a ⬝ᵥ V⁻¹ *ᵥ a)⁻¹ =
      (c - weights V a) ⬝ᵥ V *ᵥ (c - weights V a) := by
  have hw : V *ᵥ weights V a = (a ⬝ᵥ V⁻¹ *ᵥ a)⁻¹ • a := by
    rw [weights, mulVec_smul, mulVec_mulVec, Matrix.mul_nonsing_inv _ hV.det_pos.ne'.isUnit,
      one_mulVec]
  rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, swap hV (weights V a) c, hw,
    dotProduct_smul, dotProduct_smul, hc, weights_dot_design hV ha]
  simp

/-- For positive definite real `V`, nonzero design `a`, finite observations `y`, and any proposed
coefficient `b`, the objective `(y-ba)ᵀ V⁻¹ (y-ba)` exceeds its value at `b̂ = wᵀ y` by
`(aᵀ V⁻¹ a)(b-b̂)²`. Since the first factor is positive, `b̂` is the unique minimizer.
Sources: Turley et al., Nature Genetics 50 (2018), doi:10.1038/s41588-017-0009-4, Online Methods,
“Theory”, equation (2); the exact excess identity is derived here. -/
theorem objective_gap (hV : V.PosDef) (ha : a ≠ 0) (y : ι → ℝ) (b : ℝ) :
    let fit := weights V a ⬝ᵥ y
    let Q := fun s : ℝ => (y - s • a) ⬝ᵥ V⁻¹ *ᵥ (y - s • a)
    Q b - Q fit = (a ⬝ᵥ V⁻¹ *ᵥ a) * (b - fit) ^ 2 := by
  dsimp only
  simp only [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, dotProduct_smul,
    smul_dotProduct, smul_eq_mul, swap hV.inv y a, weights_dot hV]
  field_simp [(information_pos hV ha).ne'] <;> ring

end MathlibExt.Probability.Statistics.ScalarGLS
