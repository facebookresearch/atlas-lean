/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.DotProductNorm
import Mathlib.Tactic.NormNum

/-! Tests for the sup-norm bound on the dot product.

The bound `|v ⬝ᵥ w| ≤ card ι * ‖v‖ * ‖w‖` applies to any two real vectors, and the constant vector
`1` on `Fin 3` attains it: `1 ⬝ᵥ 1 = 3 = 3 * ‖1‖ * ‖1‖`. -/

@[expose] public section

open Matrix

namespace MathlibExtTest.LinearAlgebra.Matrix.DotProductNorm

-- The bound for two vectors of `ℝ³`.
example (v w : Fin 3 → ℝ) : |v ⬝ᵥ w| ≤ 3 * ‖v‖ * ‖w‖ := by
  simpa using abs_dotProduct_le_card_mul_norm_mul_norm v w

-- The constant vector `1` attains it.
example : (fun _ : Fin 3 => (1 : ℝ)) ⬝ᵥ (fun _ => 1) =
    Fintype.card (Fin 3) * ‖fun _ : Fin 3 => (1 : ℝ)‖ * ‖fun _ : Fin 3 => (1 : ℝ)‖ := by
  rw [pi_norm_const]
  norm_num [dotProduct]

end MathlibExtTest.LinearAlgebra.Matrix.DotProductNorm
