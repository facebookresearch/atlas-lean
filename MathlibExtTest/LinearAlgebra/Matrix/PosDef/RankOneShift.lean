/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.LinearAlgebra.Matrix.PosDef.RankOneShift
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.NormNum

/-! # Tests for the largest rank-one shift of a positive definite matrix -/

namespace MathlibExtTest.RankOneShift

open Matrix

/-- Non-vacuity, with the identity matrix of size `2` and the all-ones vector: `1ᵀ I⁻¹ 1 = 2`, so
`1 / 2` is the largest `v` with `I - v 1 1ᵀ` positive semidefinite, and `I - (1 / 2) 1 1ᵀ` is
singular. -/
example : IsGreatest {v : ℝ | ((1 : Matrix (Fin 2) (Fin 2) ℝ) - v • vecMulVec 1 1).PosSemidef}
      (1 / 2) ∧
    ((1 : Matrix (Fin 2) (Fin 2) ℝ) - (1 / 2 : ℝ) • vecMulVec 1 1).det = 0 := by
  have h := PosDef.one.isGreatest_posSemidef_sub_smul_vecMulVec
    (n := Fin 2) (x := 1) (by simp)
  have h2 : ((1 : Fin 2 → ℝ) ⬝ᵥ (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ *ᵥ 1)⁻¹ = 1 / 2 := by
    simp [dotProduct]
  rwa [h2] at h

/-- The vector must be nonzero: for `x = 0` every `v` keeps `A - v x xᵀ = A` positive
semidefinite, so there is no largest one. -/
example : ¬ ∃ v, IsGreatest {v : ℝ | ((1 : Matrix (Fin 2) (Fin 2) ℝ) -
    v • vecMulVec 0 0).PosSemidef} v := by
  rintro ⟨v, -, hv⟩
  have : v + 1 ≤ v := hv (show ((1 : Matrix (Fin 2) (Fin 2) ℝ) -
    (v + 1) • vecMulVec 0 0).PosSemidef by simpa using PosSemidef.one)
  linarith

end MathlibExtTest.RankOneShift
