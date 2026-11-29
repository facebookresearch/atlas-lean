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

/-- The coordinate normalization gives unit norm in the stock Euclidean space. -/
theorem UnitVector.norm_toLp {d : Type*} [Fintype d] (u : UnitVector d) :
    ‖(WithLp.toLp 2 u.coord : EuclideanSpace ℂ d)‖ = 1 := by
  have hinner : inner ℂ (WithLp.toLp 2 u.coord) (WithLp.toLp 2 u.coord) = 1 := by
    rw [EuclideanSpace.inner_toLp_toLp]
    simpa only [dotProduct, Pi.star_apply, mul_comm] using u.normalized'
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), hinner]
  simp

/-- Coordinate-preserving equivalence with the Euclidean unit sphere, including empty indices. -/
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

/-- Passing to the Euclidean unit sphere preserves each original coordinate. -/
@[simp]
theorem UnitVector.equivUnitEuclideanSphere_apply_coord {d : Type*} [Fintype d]
    (u : UnitVector d) (i : d) :
    ((UnitVector.equivUnitEuclideanSphere d) u).val i = u.coord i := rfl

/-- Passing back from the Euclidean unit sphere preserves each sphere coordinate. -/
@[simp]
theorem UnitVector.equivUnitEuclideanSphere_symm_apply_coord {d : Type*} [Fintype d]
    (x : Metric.sphere (0 : EuclideanSpace ℂ d) 1) (i : d) :
    ((UnitVector.equivUnitEuclideanSphere d).symm x).coord i = x.val i := rfl

end Complex
