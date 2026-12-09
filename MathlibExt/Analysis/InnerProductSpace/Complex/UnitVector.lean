/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
  Author: @toskua, Avocado
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Star.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Finite normalized complex vectors

For a finite index type I, a UnitVector I has coordinates z_i∈ℂ satisfying ∑i conj(z_i)z_i=1.
This is unit norm in the standard Hermitian ℓ² product on ℂ^I.
-/

@[expose] public section

open scoped BigOperators
open Complex

namespace Complex

/-- **Complex unit vector by coordinates.**

For a finite index type I, UnitVector I consists of z:I→ℂ with ∑i conj(z_i)z_i=1, equivalently
∑i|z_i|²=1.
-/
structure UnitVector (d : Type*) [Fintype d] where
  /-- **Coordinates of a finite complex unit vector.**

For finite I and u:UnitVector I, the field coord:I→ℂ gives z_i with ∑i conj(z_i)z_i=1.
-/
  coord : d → ℂ
  normalized' : ∑ i, star (coord i) * coord i = 1

instance {d : Type*} [Fintype d] :
    CoeFun (UnitVector d) (fun _ => d → ℂ) where
  coe := UnitVector.coord

@[ext]
theorem UnitVector.ext {d : Type*} [Fintype d]
    {u v : UnitVector d} (h : ∀ i, u.coord i = v.coord i) : u = v := by
  have hfun : u.coord = v.coord := funext h
  cases u with
  | mk coord₁ norm₁ =>
    cases v with
    | mk coord₂ norm₂ =>
      simp_all

/-- For any finite I and normalized complex coordinates u (∑ i, conj(u_i)u_i = 1),
their realization in EuclideanSpace ℂ I has norm one. -/
theorem UnitVector.norm_toLp {d : Type*} [Fintype d] (u : UnitVector d) :
    ‖(WithLp.toLp 2 u.coord : EuclideanSpace ℂ d)‖ = 1 := by
  have hinner : inner ℂ (WithLp.toLp 2 u.coord) (WithLp.toLp 2 u.coord) = 1 := by
    rw [EuclideanSpace.inner_toLp_toLp]
    simpa only [dotProduct, Pi.star_apply, mul_comm] using u.normalized'
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), hinner]
  simp

/-- For any finite I, complex coordinates satisfying ∑ i, conj(u_i)u_i = 1 are in
coordinate-preserving bijection with Metric.sphere (0 : EuclideanSpace ℂ I) 1.
Both directions keep every coordinate, including when I is empty. -/
noncomputable def UnitVector.equivUnitEuclideanSphere (d : Type*) [Fintype d] :
    UnitVector d ≃ Metric.sphere (0 : EuclideanSpace ℂ d) 1 where
  toFun u := ⟨WithLp.toLp 2 u.coord, mem_sphere_zero_iff_norm.mpr u.norm_toLp⟩
  invFun x :=
    { coord := WithLp.ofLp x.val
      normalized' := by
        have hinner : inner ℂ x.val x.val = 1 :=
          inner_self_eq_one_of_norm_eq_one (mem_sphere_zero_iff_norm.mp x.property)
        rw [EuclideanSpace.inner_eq_star_dotProduct] at hinner
        simpa only [dotProduct, Pi.star_apply, mul_comm] using hinner }
  left_inv u := by
    apply UnitVector.ext
    intro i
    rfl
  right_inv x := by
    apply Subtype.ext
    rfl

/-- For any finite I, u : UnitVector I and i : I, the image
(equivUnitEuclideanSphere I) u in the complex Euclidean unit sphere has coordinate u.coord i. -/
@[simp]
theorem UnitVector.equivUnitEuclideanSphere_apply_coord {d : Type*} [Fintype d]
    (u : UnitVector d) (i : d) :
    ((UnitVector.equivUnitEuclideanSphere d) u).val i = u.coord i := rfl

/-- For any finite I, x ∈ Metric.sphere (0 : EuclideanSpace ℂ I) 1 and i : I,
the coordinate vector (equivUnitEuclideanSphere I).symm x has coordinate x_i at i. -/
@[simp]
theorem UnitVector.equivUnitEuclideanSphere_symm_apply_coord {d : Type*} [Fintype d]
    (x : Metric.sphere (0 : EuclideanSpace ℂ d) 1) (i : d) :
    ((UnitVector.equivUnitEuclideanSphere d).symm x).coord i = x.val i := rfl

end Complex
