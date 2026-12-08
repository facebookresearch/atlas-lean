/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.InnerProductSpace.EuclideanCross
public import MathlibExt.LinearAlgebra.CrossProduct

/-! # TRIAD attitude from two vector observations -/

open scoped RealInnerProductSpace Matrix

namespace WantedExt.Physics

/-- Let `r₁`, `r₂` be unit reference-frame vectors and `b₁`, `b₂` unit body-frame vectors in
`ℝ³`, with both cross products nonzero. Normalize these cross products to obtain `r₃` and `b₃`,
and set `A_T = b₁ r₁ᵀ + b₃ r₃ᵀ + (b₁ × b₃) (r₁ × r₃)ᵀ`. Then:

1. `A_T ∈ SO(3)`, `A_T r₁ = b₁`, and `A_T r₃ = b₃`;
2. `A_T r₂ = b₂` if and only if `⟪b₁, b₂⟫ = ⟪r₁, r₂⟫`;
3. under this inner-product equality, `A_T` is the unique matrix in `SO(3)` mapping `r₁` to
   `b₁` and `r₂` to `b₂`.

Matrix outer products and matrix-vector multiplication use the coordinates `WithLp.ofLp`.

Source: F. L. Markley, *Attitude Determination Using Two Vector Measurements*, NASA Goddard
Space Flight Center (1998), section "TRIAD", Eqs. (3)–(9) and the paragraph after Eq. (14),
https://ntrs.nasa.gov/citations/19990052720. -/
public theorem_wanted triad_attitude (r₁ r₂ b₁ b₂ : EuclideanSpace ℝ (Fin 3))
    (hr₁ : ‖r₁‖ = 1) (hr₂ : ‖r₂‖ = 1) (hb₁ : ‖b₁‖ = 1) (hb₂ : ‖b₂‖ = 1)
    (hr_cross : EuclideanSpace.cross r₁ r₂ ≠ 0)
    (hb_cross : EuclideanSpace.cross b₁ b₂ ≠ 0) :
    let r₃ := ‖EuclideanSpace.cross r₁ r₂‖⁻¹ • EuclideanSpace.cross r₁ r₂
    let b₃ := ‖EuclideanSpace.cross b₁ b₂‖⁻¹ • EuclideanSpace.cross b₁ b₂
    let A_T : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.vecMulVec (WithLp.ofLp b₁) (WithLp.ofLp r₁) +
      Matrix.vecMulVec (WithLp.ofLp b₃) (WithLp.ofLp r₃) +
      Matrix.vecMulVec (WithLp.ofLp (EuclideanSpace.cross b₁ b₃))
        (WithLp.ofLp (EuclideanSpace.cross r₁ r₃))
    (A_T ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      A_T *ᵥ WithLp.ofLp r₁ = WithLp.ofLp b₁ ∧
      A_T *ᵥ WithLp.ofLp r₃ = WithLp.ofLp b₃) ∧
    (A_T *ᵥ WithLp.ofLp r₂ = WithLp.ofLp b₂ ↔ ⟪b₁, b₂⟫ = ⟪r₁, r₂⟫) ∧
    (⟪b₁, b₂⟫ = ⟪r₁, r₂⟫ → ∀ A : Matrix (Fin 3) (Fin 3) ℝ,
      A ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ →
      A *ᵥ WithLp.ofLp r₁ = WithLp.ofLp b₁ →
      A *ᵥ WithLp.ofLp r₂ = WithLp.ofLp b₂ → A = A_T)

end WantedExt.Physics
