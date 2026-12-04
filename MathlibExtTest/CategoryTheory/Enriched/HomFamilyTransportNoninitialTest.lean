/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Enriched.HomTransport
public import Mathlib.CategoryTheory.Monoidal.Types.Basic
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.Data.ZMod.Defs

/-!
# Noninitial full-Hom transport

The one-object category has the two-element group as its Hom object.
Translation by its nonidentity element changes the unit and multiplication
on the transported Hom. These tests evaluate the constructed unit,
composition and comparison on that noninitial object.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory MonoidalCategory Limits

namespace MathlibExtTest.HomFamilyTransportNoninitial

private abbrev FlipGroup := Multiplicative (ZMod 2)
private abbrev Index := SingleObj FlipGroup
private abbrev star : Index := SingleObj.star FlipGroup
private abbrev flip : FlipGroup := Multiplicative.ofAdd (1 : ZMod 2)

local instance : EnrichedCategory (Type) Index := enrichedCategoryTypeOfCategory Index

private def family (_ _ : Index) : Type := FlipGroup

private def theta (X Y : Index) : family X Y ≅ (X ⟶[Type] Y) :=
  ({ toFun := fun g => flip * g
     invFun := fun g => flip⁻¹ * g
     left_inv := by intro g; simp
     right_inv := by intro g; simp } : FlipGroup ≃ FlipGroup).toIso

@[instance_reducible]
private def transported : EnrichedCategory (Type) Index :=
  EnrichedHomTransport.enrichedCategoryOnOriginalObjects family
    (fun X Y => (theta X Y).symm)

private theorem flip_ne_one : flip ≠ (1 : FlipGroup) := by decide

private theorem hom_noninitial : ¬ Nonempty (IsInitial (family star star)) := by
  rintro ⟨h⟩
  have he := h.hom_ext (↾fun _ => false) (↾fun _ => true)
  have hb := congrArg (fun f : FlipGroup ⟶ Bool => f (1 : FlipGroup)) he
  cases hb

private theorem transported_unit :
    (@eId (Type) _ _ Index transported star : PUnit ⟶ FlipGroup) PUnit.unit = flip⁻¹ := by
  change flip⁻¹ * (1 : FlipGroup) = flip⁻¹
  exact mul_one _

private theorem transported_composition :
    (@eComp (Type) _ _ Index transported star star star :
      FlipGroup × FlipGroup ⟶ FlipGroup) ((1 : FlipGroup), (1 : FlipGroup)) = flip := by
  change flip⁻¹ * ((flip * (1 : FlipGroup)) * (flip * (1 : FlipGroup))) = flip
  simp

private theorem unit_changes :
    (@eId (Type) _ _ Index transported star : PUnit ⟶ FlipGroup) PUnit.unit ≠
      (eId (Type) star : PUnit ⟶ FlipGroup) PUnit.unit := by
  rw [transported_unit]
  change flip⁻¹ ≠ (1 : FlipGroup)
  intro h
  apply flip_ne_one
  exact (inv_eq_one.mp h)

private theorem multiplication_changes :
    (@eComp (Type) _ _ Index transported star star star :
      FlipGroup × FlipGroup ⟶ FlipGroup) ((1 : FlipGroup), (1 : FlipGroup)) ≠
      (eComp (Type) star star star : FlipGroup × FlipGroup ⟶ FlipGroup)
        ((1 : FlipGroup), (1 : FlipGroup)) := by
  rw [transported_composition]
  change flip ≠ (1 : FlipGroup) * 1
  simpa only [mul_one] using flip_ne_one

private def originalTheta (X Y : Index) : family X Y ≅ (X ⟶[Type] Y) :=
  Iso.refl _

private def comparison :=
  EnrichedHomTransport.comparisonFunctor family (fun X Y => (theta X Y).symm)
    family originalTheta

private def comparisonMap (X Y : Index) : FlipGroup ⟶ FlipGroup :=
  @EnrichedFunctor.map (Type) _ _ Index transported Index
    (EnrichedHomTransport.enrichedCategoryOnOriginalObjects family originalTheta) comparison X Y

private theorem comparison_changes_one :
    comparisonMap star star (1 : FlipGroup) = flip := by
  change flip * 1 = flip
  exact mul_one _

private theorem comparison_unit_value :
    ((@eId (Type) _ _ Index transported star) ≫ comparisonMap star star)
      PUnit.unit = (1 : FlipGroup) := by
  change flip * (flip⁻¹ * 1) = 1
  simp

end MathlibExtTest.HomFamilyTransportNoninitial
