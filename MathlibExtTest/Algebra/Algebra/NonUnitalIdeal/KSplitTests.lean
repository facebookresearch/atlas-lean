/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Algebra.NonUnitalIdeal.KSplit
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Split product ideals and the nonsplit even integers

The first-coordinate ideal in ℤ×ℤ has a quotient section with values
(0,b). Its native split-exact equivalence reconstructs (2,3).
Swapping the two coordinates induces the actual maps of ideals and
quotients. In contrast, the quotient by 2ℤ has no integer-linear section.
-/

set_option autoImplicit false

noncomputable section

namespace NonUnitalSubalgebra

universe u v

/-- For a commutative ring R and a ring A, an `Algebra R A` parameter elaborates inside
namespace `NonUnitalSubalgebra`. -/
example {R : Type u} [CommRing R] {A : Type v} [Ring A] [Algebra R A] : True := trivial

end NonUnitalSubalgebra

namespace KSplitTests

open NonUnitalSubalgebra

private def I : NonUnitalSubalgebra ℤ (ℤ × ℤ) where
  carrier := {a | a.2 = 0}
  zero_mem' := rfl
  add_mem' := by
    intro a b ha hb
    change a.2 + b.2 = 0
    rw [ha, hb, zero_add]
  mul_mem' := by
    intro a b ha hb
    change a.2 * b.2 = 0
    rw [ha, zero_mul]
  smul_mem' := by
    intro r a ha
    change r * a.2 = 0
    rw [ha, mul_zero]

private instance : I.IsTwoSided where
  mul_mem_left a {x} hx := by
    change a.2 * x.2 = 0
    rw [hx, mul_zero]
  mul_mem_right {x} hx a := by
    change x.2 * a.2 = 0
    rw [hx, zero_mul]

private def J : NonUnitalSubalgebra ℤ (ℤ × ℤ) where
  carrier := {a | a.1 = 0}
  zero_mem' := rfl
  add_mem' := by
    intro a b ha hb
    change a.1 + b.1 = 0
    rw [ha, hb, zero_add]
  mul_mem' := by
    intro a b ha hb
    change a.1 * b.1 = 0
    rw [ha, zero_mul]
  smul_mem' := by
    intro r a ha
    change r * a.1 = 0
    rw [ha, mul_zero]

private instance : J.IsTwoSided where
  mul_mem_left a {x} hx := by
    change a.1 * x.1 = 0
    rw [hx, mul_zero]
  mul_mem_right {x} hx a := by
    change x.1 * a.1 = 0
    rw [hx, zero_mul]

private abbrev q := Quotient.mkL I
private def quotientCoordinate : I.Quotient →ₗ[ℤ] ℤ :=
  I.toSubmodule.liftQ (LinearMap.snd ℤ ℤ ℤ) (by
    intro a ha
    exact ha)

private def splitting : I.KSplit where
  sectionMap := (LinearMap.inr ℤ ℤ ℤ).comp quotientCoordinate
  section_spec := by
    apply LinearMap.ext
    intro z
    refine _root_.Quotient.inductionOn z ?_
    intro a
    change q (0, a.2) = q a
    have hI : q (a.1, 0) = 0 :=
      (Submodule.Quotient.mk_eq_zero I.toSubmodule).mpr rfl
    have ha : (a.1, 0) + (0, a.2) = a := by ext <;> simp
    have h := q.map_add (a.1, 0) (0, a.2)
    rw [ha, hI, zero_add] at h
    exact h.symm

private def swap : (ℤ × ℤ) →ₙₐ[ℤ] (ℤ × ℤ) where
  toFun := Prod.swap
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl

private lemma preserves : ∀ a ∈ I.toSubmodule, swap a ∈ J.toSubmodule := by
  intro a ha
  exact ha

example : splitting.sectionMap (q (2, 3)) = (0, 3) := rfl

example : (splitting.projection (2, 3) : ℤ × ℤ) = (2, 0) := by
  rw [splitting.projection_val]
  rfl

example : splitting.productEquiv (⟨(2, 0), rfl⟩, q (0, 3)) = (2, 3) := by
  rw [splitting.productEquiv_apply]
  rfl

example : (splitting.productEquiv.symm (2, 3)).1.val = (2, 0) ∧
    quotientCoordinate (splitting.productEquiv.symm (2, 3)).2 = 3 := by
  rw [splitting.productEquiv_symm_apply, splitting.projection_val]
  constructor <;> rfl

example : mapQuotient J swap preserves ((NonUnitalSubalgebra.Quotient.mk I) (2, 3)) =
    (NonUnitalSubalgebra.Quotient.mk J) (3, 2) :=
  mapQuotient_quotientMap J swap preserves (2, 3)

example : NonUnitalSubalgebraClass.subtype J (mapIdeal J swap preserves ⟨(2, 0), rfl⟩) = (0, 2) :=
  inclusion_mapIdeal J swap preserves ⟨(2, 0), rfl⟩

private def twoZ : NonUnitalSubalgebra ℤ ℤ where
  carrier := {a | (2 : ℤ) ∣ a}
  zero_mem' := dvd_zero 2
  add_mem' := by
    rintro a b ⟨r, rfl⟩ ⟨s, rfl⟩
    exact ⟨r + s, by ring⟩
  mul_mem' := by
    rintro a b ⟨r, rfl⟩ hb
    exact ⟨r * b, by ring⟩
  smul_mem' := by
    rintro a b ⟨r, rfl⟩
    exact ⟨a * r, by change a * (2 * r) = 2 * (a * r); ring⟩

private instance : twoZ.IsTwoSided where
  mul_mem_left a {x} hx := by
    rcases hx with ⟨r, rfl⟩
    exact ⟨a * r, by ring⟩
  mul_mem_right {x} hx a := by
    rcases hx with ⟨r, rfl⟩
    exact ⟨r * a, by ring⟩

example : IsEmpty twoZ.KSplit := by
  refine ⟨fun s => ?_⟩
  let q₂ := Quotient.mkL twoZ
  let c : twoZ.Quotient := q₂ 1
  have hq : q₂ 2 = 0 :=
    (Submodule.Quotient.mk_eq_zero twoZ.toSubmodule).mpr ⟨1, rfl⟩
  have hc : c + c = 0 := by
    change q₂ 1 + q₂ 1 = 0
    rw [← map_add]
    exact hq
  have hs := congrArg s.sectionMap hc
  rw [map_add, map_zero] at hs
  have htwo : (2 : ℤ) * s.sectionMap c = 0 := by
    rw [two_mul]
    exact hs
  have hz : s.sectionMap c = 0 :=
    (mul_eq_zero.mp htwo).resolve_left (by norm_num : (2 : ℤ) ≠ 0)
  have hsection := s.quotient_section c
  rw [hz, map_zero] at hsection
  have hmem : (1 : ℤ) ∈ twoZ :=
    (Quotient.mk_eq_zero twoZ 1).mp hsection.symm
  exact (by norm_num : ¬ ((2 : ℤ) ∣ 1)) hmem

end KSplitTests
