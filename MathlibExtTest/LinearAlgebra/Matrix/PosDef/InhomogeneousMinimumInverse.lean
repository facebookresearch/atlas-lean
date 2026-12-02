/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.PosDef.InhomogeneousMinimumInverse
import MathlibExt.LinearAlgebra.Matrix.PosDef.SuccessiveMinimaCharacterization

open Matrix

variable {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ}

-- Autissier's Lemme 2.1: `2 μ(Y) λ₁(Y⁻¹) ≥ 1`, with `λ₁(Y⁻¹)² = succMin` of `Y⁻¹` at `0`.
example (hY : Y.PosDef) (hg : 0 < g) :
    1 ≤ 2 * hY.inhomogeneousMinimum * √(hY.inv.succMin ⟨0, hg⟩) :=
  hY.one_le_two_mul_inhomogeneousMinimum_mul_sqrt_succMin_inv hg

-- The square of the first minimum is the least value of `ᵗm Y⁻¹ m` on `ℤ^g ∖ {0}`.
example (hY : Y.PosDef) (hg : 0 < g) (m : Fin g → ℤ) (hm : m ≠ 0) :
    √(hY.inv.succMin ⟨0, hg⟩) ^ 2 ≤ (Int.cast ∘ m : Fin g → ℝ) ⬝ᵥ Y⁻¹ *ᵥ (Int.cast ∘ m) := by
  rw [Real.sq_sqrt (hY.inv.succMin_pos _).le]
  exact (hY.inv.isGreedyMinima_greedyMinVec.isLeast hg).2 ⟨m, hm, rfl⟩

-- In particular `μ(Y) > 0` for `g ≥ 1`.
example (hY : Y.PosDef) (hg : 0 < g) : 0 < hY.inhomogeneousMinimum := by
  have h := hY.one_le_two_mul_inhomogeneousMinimum_mul_sqrt_succMin_inv hg
  rcases hY.inhomogeneousMinimum_nonneg.lt_or_eq with h0 | h0
  · exact h0
  · rw [← h0] at h
    norm_num at h
