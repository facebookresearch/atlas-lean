/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Regression.PenalizedLeastSquares

/-!
# Tests for penalized least squares and orthogonalizing regularizers

* With the identity as penalty, the penalized estimate is the ridge estimate, and it minimizes the
  ridge objective.
* The identity matrix orthogonalizes `⊥` and `⊤`, as `0ᵀ 0 + 1ᵀ 1` with null spaces `⊤` and `⊥`.
* With `K = 1` on two points, one measurement at the first point and `β = 1`, the estimate in
  function space is `K_{*X} (K_{XX} + I)⁻¹ y`.
-/

@[expose] public section

namespace Cslib.MachineLearning.PenalizedLeastSquaresTests

open Cslib.MachineLearning LeastSquares Matrix

/-- The penalized estimate with penalty `1` is the ridge estimate. -/
example (X : Matrix (Fin 3) (Fin 2) ℝ) (y : Fin 3 → ℝ) :
    penalizedEstimate X y 1 2 = ridgeEstimate X y 2 :=
  penalizedEstimate_one X y 2

/-- With penalty `1` and `β = 2`, the penalized estimate minimizes the ridge objective. -/
example (X : Matrix (Fin 3) (Fin 2) ℝ) (y : Fin 3 → ℝ) (θ : Fin 2 → ℝ) :
    ridge X y 2 (penalizedEstimate X y 1 2) ≤ ridge X y 2 θ := by
  rw [← penalizedObjective_one, ← penalizedObjective_one]
  exact penalizedObjective_penalizedEstimate_le PosDef.one (by norm_num) θ

/-- A vector other than the estimate has a strictly larger objective. -/
example (M : Matrix (Fin 2) (Fin 2) ℝ) (y : Fin 2 → ℝ) (w : Fin 2 → ℝ)
    (hw : w ≠ penalizedEstimate M y 1 1) :
    penalizedObjective M y 1 1 (penalizedEstimate M y 1 1) < penalizedObjective M y 1 1 w :=
  penalizedObjective_penalizedEstimate_lt PosDef.one one_pos hw

/-- The identity matrix orthogonalizes `⊥` and `⊤`: it is `0ᵀ 0 + 1ᵀ 1`, where `0` has null space
`⊤` and `1` has null space `⊥`. -/
example : Orthogonalizes (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊥ ⊤ := by
  have h := orthogonalizes_of_eq_add (V₁ := (⊥ : Submodule ℝ (Fin 2 → ℝ))) (V₂ := ⊤)
    isCompl_bot_top (0 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
    (by ext v; simp) (by ext v; simp [toLin'_one])
  simpa using h

/-- With `K = 1` on two points, one measurement at the first point and `β = 1`, the estimate in
function space is `K_{*X} (K_{XX} + I)⁻¹ y`. -/
example (y : Fin 1 → ℝ) :
    penalizedEstimate ((1 : Matrix (Fin 2) (Fin 2) ℝ).submatrix (fun _ : Fin 1 => 0) id) y
        (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ 1 =
      ((1 : Matrix (Fin 2) (Fin 2) ℝ).submatrix id (fun _ : Fin 1 => 0) *
        ((1 : Matrix (Fin 2) (Fin 2) ℝ).submatrix (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 0) +
          (1 : ℝ) • 1)⁻¹) *ᵥ y :=
  penalizedEstimate_submatrix_one_inv PosDef.one _ y one_pos

end Cslib.MachineLearning.PenalizedLeastSquaresTests
