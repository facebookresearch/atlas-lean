/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.Orthogonalizes
import Mathlib.Algebra.Order.Star.Real

/-!
# Tests for orthogonalizing positive definite matrices

* The identity matrix orthogonalizes `⊥` and `⊤`, as `0ᵀ 0 + 1ᵀ 1`, where `0` has null space `⊤`
  and `1` has null space `⊥`; so it is such a sum of square matrices.
* With `Φ = 1`, whose null space is `⊥`, `Δ = 1` and `B = 0`, whose null space is `⊤`,
  `1ᵀ 1 1 + 0ᵀ 0` orthogonalizes `⊤` and `⊥`.
-/

@[expose] public section

open _root_.Matrix

namespace MathlibExtTest.LinearAlgebra.Matrix.Orthogonalizes

/-- The identity matrix orthogonalizes `⊥` and `⊤`: it is `0ᵀ 0 + 1ᵀ 1`, where `0` has null space
`⊤` and `1` has null space `⊥`. -/
theorem orthogonalizes_one_bot_top : Orthogonalizes (1 : _root_.Matrix (Fin 2) (Fin 2) ℝ) ⊥ ⊤ := by
  have h := orthogonalizes_of_eq_add (V₁ := (⊥ : Submodule ℝ (Fin 2 → ℝ))) (V₂ := ⊤)
    isCompl_bot_top (0 : _root_.Matrix (Fin 2) (Fin 2) ℝ) (1 : _root_.Matrix (Fin 2) (Fin 2) ℝ)
    (by ext v; simp) (by ext v; simp [toLin'_one])
  simpa using h

/-- So the identity matrix is `Aᵀ A + Bᵀ B` with null spaces of `A` and `B` equal to `⊤` and `⊥`. -/
example : ∃ A B : _root_.Matrix (Fin 2) (Fin 2) ℝ,
    (1 : _root_.Matrix (Fin 2) (Fin 2) ℝ) = Aᵀ * A + Bᵀ * B ∧
    LinearMap.ker (toLin' A) = ⊤ ∧ LinearMap.ker (toLin' B) = ⊥ :=
  (orthogonalizes_iff isCompl_bot_top 1).1 orthogonalizes_one_bot_top

/-- With `Φ = 1`, `Δ = 1` and `B = 0`, the matrix `1ᵀ 1 1 + 0ᵀ 0` orthogonalizes `⊤` and the null
space `⊥` of `1`. -/
example : Orthogonalizes ((1 : _root_.Matrix (Fin 2) (Fin 2) ℝ)ᵀ * 1 * 1 +
      (0 : _root_.Matrix (Fin 2) (Fin 2) ℝ)ᵀ * 0) ⊤
    (LinearMap.ker (toLin' (1 : _root_.Matrix (Fin 2) (Fin 2) ℝ))) :=
  orthogonalizes_transpose_mul_mul_add (by simpa [toLin'_one] using isCompl_top_bot) PosDef.one 0
    (by ext v; simp)

end MathlibExtTest.LinearAlgebra.Matrix.Orthogonalizes
