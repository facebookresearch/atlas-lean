/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.LinearAlgebra.CrossProduct

import Mathlib.Geometry.Euclidean.Angle.Unoriented.CrossProduct

/-!
# The cross product on `EuclideanSpace ℝ (Fin 3)`

Mathlib's `crossProduct` is defined on `Fin 3 → R`. This file transports it to the Euclidean space
`EuclideanSpace ℝ (Fin 3)`, as a bilinear map `EuclideanSpace.cross`, and restates its basic
identities in terms of the inner product and the angle.

## Main definitions

* `EuclideanSpace.cross : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) →ₗ[ℝ]
  EuclideanSpace ℝ (Fin 3)`.

## Main results

* `EuclideanSpace.cross_anticomm`, `EuclideanSpace.cross_self`.
* `EuclideanSpace.inner_eq_ofLp_dotProduct`: the inner product as a dot product of coordinates.
* `EuclideanSpace.inner_self_cross`, `EuclideanSpace.inner_cross_self`: `x × y` is orthogonal to
  `x` and `y`.
* `EuclideanSpace.inner_cross_permutation`: the triple product is invariant under cyclic
  permutations.
* `EuclideanSpace.inner_cross_cross`: Lagrange's identity.
* `EuclideanSpace.cross_cross_eq_smul_sub_smul`: the vector triple product.
* `EuclideanSpace.norm_cross`: `‖x × y‖ = ‖x‖ ‖y‖ sin (angle x y)`.
* `EuclideanSpace.linearIndependent_of_inner_cross_ne_zero`: three vectors with nonzero triple
  product are linearly independent.
* `Module.Basis.exists_linearIsometryEquiv_of_inner_eq`: in real inner product spaces, two bases
  with the same Gram matrix differ by a linear isometric equivalence.

## References

* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open InnerProductGeometry
open scoped RealInnerProductSpace Matrix

namespace EuclideanSpace

local notation "V3" => EuclideanSpace ℝ (Fin 3)

/-- The cross product on `EuclideanSpace ℝ (Fin 3)`, as a bilinear map: Mathlib's `crossProduct`
on `Fin 3 → ℝ`, transported along `WithLp.linearEquiv`. -/
noncomputable def cross : V3 →ₗ[ℝ] V3 →ₗ[ℝ] V3 :=
  (crossProduct.compl₁₂ (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap).compr₂
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap

theorem cross_apply (x y : V3) :
    cross x y = WithLp.toLp 2 (WithLp.ofLp x ⨯₃ WithLp.ofLp y) :=
  rfl

@[simp]
theorem ofLp_cross (x y : V3) : WithLp.ofLp (cross x y) = WithLp.ofLp x ⨯₃ WithLp.ofLp y :=
  rfl

/-- The real inner product on `EuclideanSpace ℝ (Fin 3)` is the dot product of the coordinates. -/
theorem inner_eq_ofLp_dotProduct (x y : V3) :
    ⟪x, y⟫ = WithLp.ofLp x ⬝ᵥ WithLp.ofLp y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

/-- The cross product is antisymmetric. -/
@[simp]
theorem cross_anticomm (x y : V3) : -cross x y = cross y x := by
  apply WithLp.ofLp_injective
  exact _root_.cross_anticomm (WithLp.ofLp x) (WithLp.ofLp y)

/-- The cross product of a vector with itself is zero. -/
@[simp]
theorem cross_self (x : V3) : cross x x = 0 := by
  apply WithLp.ofLp_injective
  exact _root_.cross_self _

/-- The cross product `x × y` is orthogonal to `x`. -/
@[simp]
theorem inner_self_cross (x y : V3) : ⟪x, cross x y⟫ = 0 := by
  simp [inner_eq_ofLp_dotProduct, ofLp_cross]

/-- The cross product `x × y` is orthogonal to `y`. -/
@[simp]
theorem inner_cross_self (x y : V3) : ⟪y, cross x y⟫ = 0 := by
  simp [inner_eq_ofLp_dotProduct, ofLp_cross]

/-- The triple product is invariant under cyclic permutations. -/
theorem inner_cross_permutation (x y z : V3) : ⟪x, cross y z⟫ = ⟪y, cross z x⟫ := by
  simp only [inner_eq_ofLp_dotProduct, ofLp_cross]
  exact triple_product_permutation _ _ _

/-- The triple product is the determinant of the matrix with rows `x`, `y`, `z`. -/
theorem inner_cross_eq_det (x y z : V3) :
    ⟪x, cross y z⟫ = Matrix.det ![WithLp.ofLp x, WithLp.ofLp y, WithLp.ofLp z] := by
  rw [inner_eq_ofLp_dotProduct, ofLp_cross, triple_product_eq_det]

/-- Lagrange's identity: `⟪x × y, z × w⟫ = ⟪x, z⟫ ⟪y, w⟫ - ⟪x, w⟫ ⟪y, z⟫`. -/
theorem inner_cross_cross (x y z w : V3) :
    ⟪cross x y, cross z w⟫ = ⟪x, z⟫ * ⟪y, w⟫ - ⟪x, w⟫ * ⟪y, z⟫ := by
  simp only [inner_eq_ofLp_dotProduct, ofLp_cross]
  exact cross_dot_cross _ _ _ _

/-- The vector triple product: `(x × y) × z = ⟪x, z⟫ • y - ⟪y, z⟫ • x`. -/
theorem cross_cross_eq_smul_sub_smul (x y z : V3) :
    cross (cross x y) z = ⟪x, z⟫ • y - ⟪y, z⟫ • x := by
  apply WithLp.ofLp_injective
  simpa only [ofLp_cross, inner_eq_ofLp_dotProduct, WithLp.ofLp_sub, WithLp.ofLp_smul] using
    _root_.cross_cross_eq_smul_sub_smul (WithLp.ofLp x) (WithLp.ofLp y) (WithLp.ofLp z)

/-- `(z × x) × (x × y) = ⟪x, y × z⟫ • x`. -/
theorem cross_cross_cross_eq_inner_smul (x y z : V3) :
    cross (cross z x) (cross x y) = ⟪x, cross y z⟫ • x := by
  rw [EuclideanSpace.cross_cross_eq_smul_sub_smul, inner_self_cross, zero_smul, sub_zero,
    EuclideanSpace.inner_cross_permutation z x y]

/-- `‖x × y‖ = ‖x‖ ‖y‖ sin (angle x y)`. -/
theorem norm_cross (x y : V3) : ‖cross x y‖ = ‖x‖ * ‖y‖ * Real.sin (angle x y) :=
  norm_ofLp_crossProduct x y

/-- Three vectors with nonzero triple product are linearly independent. -/
theorem linearIndependent_of_inner_cross_ne_zero {x y z : V3} (h : ⟪x, cross y z⟫ ≠ 0) :
    LinearIndependent ℝ ![x, y, z] := by
  apply LinearIndependent.of_comp (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap
  have hv : (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap ∘ ![x, y, z] =
      ![WithLp.ofLp x, WithLp.ofLp y, WithLp.ofLp z] := by
    ext i
    fin_cases i <;> rfl
  rw [hv]
  apply Matrix.linearIndependent_rows_of_det_ne_zero
  have h' := h
  rw [inner_cross_eq_det] at h'
  exact h'

end EuclideanSpace

/-- In real inner product spaces, two bases indexed by the same finite type with the same Gram
matrix differ by a linear isometric equivalence. -/
theorem Module.Basis.exists_linearIsometryEquiv_of_inner_eq {ι E F : Type*} [Finite ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (b : Module.Basis ι ℝ E) (c : Module.Basis ι ℝ F) (h : ∀ i j, ⟪b i, b j⟫ = ⟪c i, c j⟫) :
    ∃ f : E ≃ₗᵢ[ℝ] F, ∀ i, f (b i) = c i := by
  have := Fintype.ofFinite ι
  let e : E ≃ₗ[ℝ] F := b.equiv c (Equiv.refl ι)
  have he (i : ι) : e (b i) = c i := by simp [e]
  have hi (x y : E) : ⟪e x, e y⟫ = ⟪x, y⟫ := by
    rw [← b.sum_repr x, ← b.sum_repr y]
    simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right, he, h]
  exact ⟨e.isometryOfInner hi, he⟩
