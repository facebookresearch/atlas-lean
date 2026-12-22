/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Pulling a precision matrix back from compressed observations

Taking measurements in the columns of `W` compresses a covariance `V` to `Wᵀ V W`.
Its inverse acts on the smaller coordinate space. Pulling the corresponding bilinear form
back to the original observations is useful even when `V` itself is singular.
-/

@[expose] public section

namespace Matrix

variable {ι κ R : Type*} [CommRing R] [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- For a finite rectangular matrix `W` and a square matrix `V` over a commutative ring,
`W (Wᵀ V W)⁻¹ Wᵀ` is the pullback of the inverse of the compression. The matrix inverse is
zero if the compressed determinant is not a unit. This is not generally an orthogonal projector.

Sources:
derived from the compression in Burgess et al., *Genetic Epidemiology* 41 (2017),
§3.3, equation (3), DOI 10.1002/gepi.22077. -/
noncomputable def compressedPrecision (W : Matrix ι κ R) (V : Matrix ι ι R) : Matrix ι ι R :=
  W * (Wᵀ * V * W)⁻¹ * Wᵀ

/-- For finite matrices over a commutative ring, evaluating the pulled-back precision on two
vectors gives the inverse-compressed bilinear form on their coordinates `Wᵀ x` and `Wᵀ y`.
No rank condition is needed with the totalized matrix inverse.

Sources:
derived here from Burgess et al. (2017), §3.3, equation (3), DOI 10.1002/gepi.22077. -/
theorem dotProduct_compressedPrecision_mulVec (W : Matrix ι κ R) (V : Matrix ι ι R) (x y : ι → R) :
    x ⬝ᵥ (compressedPrecision W V *ᵥ y) =
      (Wᵀ *ᵥ x) ⬝ᵥ ((Wᵀ * V * W)⁻¹ *ᵥ (Wᵀ *ᵥ y)) := by
  rw [compressedPrecision, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x W,
    ← mulVec_transpose W x]

/-- For finite matrices over a commutative ring, the pulled-back precision `P` satisfies
`P V P = P`. This includes noninvertible compressions, for which `P = 0` by convention.

Sources:
derived here from the inverse-compression formula in Burgess et al. (2017), §3.3,
DOI 10.1002/gepi.22077. -/
theorem compressedPrecision_mul_mul_self (W : Matrix ι κ R) (V : Matrix ι ι R) :
    compressedPrecision W V * V * compressedPrecision W V = compressedPrecision W V := by
  let C := Wᵀ * V * W
  have hC : C⁻¹ * C * C⁻¹ = C⁻¹ := by
    rcases C.nonsing_inv_cancel_or_zero with h | h
    · rw [h.1, Matrix.one_mul]
    · simp [h]
  calc _ = W * (C⁻¹ * C * C⁻¹) * Wᵀ := by simp only [compressedPrecision, C, Matrix.mul_assoc]
       _ = _ := by rw [hC]; rfl

/-- For a square change of coordinates `W` with unit determinant over a commutative ring,
pulling back the compressed precision gives `V⁻¹`, including for singular `V`.

Sources:
derived here by change of basis from Burgess et al. (2017), equations (2) and (3),
DOI 10.1002/gepi.22077. -/
theorem compressedPrecision_eq_inv_of_isUnit_det {W : Matrix κ κ R} (hW : IsUnit W.det)
    (V : Matrix κ κ R) : compressedPrecision W V = V⁻¹ := by
  calc _ = (W * W⁻¹) * V⁻¹ * ((Wᵀ)⁻¹ * Wᵀ) := by
            simp only [compressedPrecision, Matrix.mul_inv_rev, Matrix.mul_assoc]
       _ = _ := by rw [mul_nonsing_inv _ hW, nonsing_inv_mul _ (by simpa using hW),
                    Matrix.one_mul, Matrix.mul_one]

end Matrix
