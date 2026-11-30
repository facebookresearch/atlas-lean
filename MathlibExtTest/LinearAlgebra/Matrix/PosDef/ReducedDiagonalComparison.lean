/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.PosDef.ReducedDiagonalComparison

set_option autoImplicit false

open Matrix

-- The comparison, with the constant written out.
example {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ} (hR : Y.IsMinkowskiReduced) (hY : Y.PosDef)
    (n : Fin g → ℝ) :
    ((g : ℝ) * ((g : ℝ) ^ g * (9 / 4 : ℝ) ^ ((g - 1) * (g - 2) / 2)))⁻¹ *
        ∑ i, Y i i * n i ^ 2 ≤ n ⬝ᵥ Y *ᵥ n :=
  hR.inv_mul_sum_diag_mul_sq_le hY n

-- In genus one, `μ₁ = 1` and the comparison is an equality: `y₁₁ n₁² ≤ y₁₁ n₁²`.
example {Y : Matrix (Fin 1) (Fin 1) ℝ} (hR : Y.IsMinkowskiReduced) (hY : Y.PosDef)
    (n : Fin 1 → ℝ) : Y 0 0 * n 0 ^ 2 ≤ n ⬝ᵥ Y *ᵥ n := by
  have h := hR.inv_mul_sum_diag_mul_sq_le hY n
  simpa [minkowskiReducedConst] using h

#print axioms Matrix.IsMinkowskiReduced.inv_mul_sum_diag_mul_sq_le
