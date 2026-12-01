/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.PosDef.DiagonalComparison
public import MathlibExt.LinearAlgebra.Matrix.PosDef.MinkowskiReduced

/-!
# Comparison of a reduced form with its diagonal

Let `Y = (y_{ij})` be a positive definite real symmetric `g × g` matrix that is reduced in the
sense of Minkowski (`Matrix.IsMinkowskiReduced`). Then for every `n ∈ ℝ^g`

`(g μ_g)⁻¹ ∑ᵢ y_{ii} n_i² ≤ ᵗn Y n`, with `μ_g = g^g (9/4)^((g-1)(g-2)/2)` (subtraction in `ℕ`)

(`Matrix.IsMinkowskiReduced.inv_mul_sum_diag_mul_sq_le`). Minkowski's fundamental inequality
`y_{11} ⋯ y_{gg} ≤ μ_g det Y`
(`Matrix.IsMinkowskiReduced.prod_diag_le_minkowskiReducedConst_mul_det`) and the comparison
of a positive definite matrix with its diagonal
(`Matrix.PosDef.sum_diag_mul_sq_le_of_prod_diag_le`), with `μ = μ_g`, give
`∑ᵢ y_{ii} n_i² ≤ g μ_g ᵗn Y n`; divide by `g μ_g`, which is positive for `g ≥ 1`. For `g = 0`
both sides are `0`.
-/

set_option autoImplicit false

namespace Matrix

namespace IsMinkowskiReduced

variable {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ}

/-- **Comparison of a reduced form with its diagonal.** Let `Y = (y_{ij})` be a positive definite
real `g × g` matrix that is reduced in the sense of Minkowski, and
`μ_g = g^g (9/4)^((g-1)(g-2)/2)`, with subtraction in `ℕ` (`Matrix.minkowskiReducedConst`; at
`g = 0` the exponent is `0` and `μ₀ = 1`). Then for every `n ∈ ℝ^g`,
`(g μ_g)⁻¹ ∑ᵢ y_{ii} n_i² ≤ ᵗn Y n`. -/
public theorem inv_mul_sum_diag_mul_sq_le (hR : Y.IsMinkowskiReduced) (hY : Y.PosDef)
    (n : Fin g → ℝ) :
    ((g : ℝ) * minkowskiReducedConst g)⁻¹ * ∑ i, Y i i * n i ^ 2 ≤ n ⬝ᵥ Y *ᵥ n := by
  have h := hY.sum_diag_mul_sq_le_of_prod_diag_le
    (hR.prod_diag_le_minkowskiReducedConst_mul_det hY) n
  have hc : 0 ≤ (g : ℝ) * minkowskiReducedConst g := by
    unfold minkowskiReducedConst
    positivity
  have hQ : 0 ≤ n ⬝ᵥ Y *ᵥ n := hY.posSemidef.dotProduct_mulVec_nonneg n
  calc ((g : ℝ) * minkowskiReducedConst g)⁻¹ * ∑ i, Y i i * n i ^ 2
      ≤ ((g : ℝ) * minkowskiReducedConst g)⁻¹ *
          ((g : ℝ) * minkowskiReducedConst g * (n ⬝ᵥ Y *ᵥ n)) :=
        mul_le_mul_of_nonneg_left h (inv_nonneg.2 hc)
    _ ≤ n ⬝ᵥ Y *ᵥ n := by
        rcases hc.eq_or_lt with h0 | hpos
        · rw [← h0]
          simpa using hQ
        · rw [inv_mul_cancel_left₀ hpos.ne']

end IsMinkowskiReduced

end Matrix
