/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.EuclideanCross

/-!
# Tests for the cross product on `EuclideanSpace ℝ (Fin 3)`
-/

@[expose] public section

open EuclideanSpace
open scoped RealInnerProductSpace

namespace MathlibExtTest.Analysis.InnerProductSpace.EuclideanCross

-- The standard basis: `e₀ × e₁ = e₂`.
example : cross (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) =
    (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)) := by
  ext i
  fin_cases i <;> simp [cross_apply, crossProduct]

-- Bilinearity comes from the bundled map.
example (r : ℝ) (x y z : EuclideanSpace ℝ (Fin 3)) :
    cross (r • x + y) z = r • cross x z + cross y z := by
  simp

-- The triple product `⟪x, x × y⟫` vanishes, and the cross product of unit orthogonal vectors is a
-- unit vector.
example (x y : EuclideanSpace ℝ (Fin 3)) : ⟪x, cross x y⟫ = 0 := inner_self_cross x y

example (x y : EuclideanSpace ℝ (Fin 3)) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : ⟪x, y⟫ = 0) :
    ‖cross x y‖ = 1 := by
  rw [norm_cross, hx, hy, (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two x y).mp h,
    Real.sin_pi_div_two]
  ring

-- Antisymmetry is a simp lemma.
example (x y : EuclideanSpace ℝ (Fin 3)) : -cross x y = cross y x := by simp

-- Two orthonormal bases have the same Gram matrix, hence differ by a linear isometric equivalence.
example (b c : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) :
    ∃ f : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
      ∀ i, f (b.toBasis i) = c.toBasis i :=
  Module.Basis.exists_linearIsometryEquiv_of_inner_eq _ _ fun i j ↦ by
    simp [orthonormal_iff_ite.mp b.orthonormal, orthonormal_iff_ite.mp c.orthonormal]

end MathlibExtTest.Analysis.InnerProductSpace.EuclideanCross
