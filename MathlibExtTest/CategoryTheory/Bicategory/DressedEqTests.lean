/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


/-
Author: @toskua
-/

module

import MathlibExt.CategoryTheory.Bicategory.DressedEq

/-!
# Generic dressed-equality clients

Non-reflexive clients for vertical, horizontal, bicategorical, and whiskered
pasting, together with cancellation and the minimal equivalence embedding.
-/

namespace CategoryTheory.Bicategory.DressedEqTests

open CategoryTheory Bicategory
open scoped CategoryTheory.Bicategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B]

theorem commSq_adapter {x y : B} {A C D E : x ⟶ y}
    (s : A ≅ C) (t : D ≅ E) (η : A ⟶ D) (θ : C ⟶ E)
    (d : CommSq s.hom η θ t.hom) : IsoDressedEq₂ s t η θ :=
  d

theorem of_iso_nonrefl {x y : B} {A C : x ⟶ y} (α : A ≅ C) :
    IsoDressedEq₂ α (Iso.refl C) α.hom (𝟙 C) :=
  IsoDressedEq₂.of_iso α

theorem symm_nonrefl {x y : B} {A C : x ⟶ y} (α : A ≅ C) :
    IsoDressedEq₂ α.symm (Iso.refl C).symm (𝟙 C) α.hom :=
  (IsoDressedEq₂.of_iso α).symm

theorem trans_nonrefl {x y : B} {A C : x ⟶ y} (α : A ≅ C) :
    IsoDressedEq₂ (α ≪≫ Iso.refl C) (Iso.refl C ≪≫ Iso.refl C)
      α.hom (𝟙 C) :=
  (IsoDressedEq₂.of_iso α).trans (IsoDressedEq₂.refl (𝟙 C))

theorem vcomp_nonrefl {x y : B} {A C D : x ⟶ y}
    (α : A ≅ C) (η : C ⟶ D) :
    IsoDressedEq₂ α (Iso.refl D) (α.hom ≫ η) ((𝟙 C) ≫ η) :=
  IsoDressedEq₂.vcomp (IsoDressedEq₂.of_iso α)
    (IsoDressedEq₂.refl η)

theorem hcomp_nonrefl {o₀ o₁ o₂ o₃ o₄ o₅ o₆ : B}
    {f : o₀ ⟶ o₁} {g : o₁ ⟶ o₂} {h : o₂ ⟶ o₃}
    {i : o₃ ⟶ o₄} {j : o₄ ⟶ o₅} {k : o₅ ⟶ o₆} :
    IsoDressedEq₂
      (twoFactorComparisonIso (α_ f g h) (α_ i j k))
      (twoFactorComparisonIso (Iso.refl _) (Iso.refl _))
      (twoFactorComparisonHom (α_ f g h).hom (α_ i j k).hom)
      (twoFactorComparisonHom (𝟙 _) (𝟙 _)) :=
  IsoDressedEq₂.hcomp (IsoDressedEq₂.of_iso _) (IsoDressedEq₂.of_iso _)

theorem bicategoricalComp_nonrefl {o₀ o₁ o₂ o₃ : B}
    {f : o₀ ⟶ o₁} {g : o₁ ⟶ o₂} {h : o₂ ⟶ o₃} :
    IsoDressedEq₂ (α_ f g h) (Iso.refl _)
      ((α_ f g h).hom ⊗≫ (𝟙 (f ≫ g ≫ h)))
      ((𝟙 (f ≫ g ≫ h)) ⊗≫ (𝟙 (f ≫ g ≫ h))) :=
  IsoDressedEq₂.bicategoricalComp (IsoDressedEq₂.of_iso _)
    (IsoDressedEq₂.refl _) (IsoDressedEq₂.refl _)

theorem whiskerRight_nonrefl {x y z : B} {A C : x ⟶ y}
    (α : A ≅ C) (k : y ⟶ z) :
    IsoDressedEq₂ (whiskerRightIso α k) (whiskerRightIso (Iso.refl C) k)
      (whiskerRight α.hom k) (whiskerRight (𝟙 C) k) :=
  IsoDressedEq₂.whiskerRight k (IsoDressedEq₂.of_iso α)

theorem whiskerLeft_nonrefl {w₀ x y : B} {A C : x ⟶ y}
    (α : A ≅ C) (j : w₀ ⟶ x) :
    IsoDressedEq₂ (whiskerLeftIso j α) (whiskerLeftIso j (Iso.refl C))
      (whiskerLeft j α.hom) (whiskerLeft j (𝟙 C)) :=
  IsoDressedEq₂.whiskerLeft j (IsoDressedEq₂.of_iso α)

theorem cancelR_nonrefl {x y : B} {A C : x ⟶ y} (α : A ≅ C) :
    (α.hom ≫ (𝟙 C)) ≫ (Iso.refl C).inv = α.hom :=
  IsoDressedEq₂.cancelR (IsoDressedEq₂.of_iso α)

theorem cancelL_nonrefl {x y : B} {A C : x ⟶ y} (α : A ≅ C) :
    𝟙 C = α.inv ≫ α.hom ≫ (Iso.refl C).hom :=
  IsoDressedEq₂.cancelL (IsoDressedEq₂.of_iso α)

theorem homogeneous_roundtrip {x y : B} {A C : x ⟶ y} (η θ : A ⟶ C)
    (h : η = θ) :
    IsoDressedEq₂ (Iso.refl A) (Iso.refl C) η θ :=
  IsoDressedEq₂.of_eq h

theorem equivalence_embedding (a : B) :
    EquivDressedEq₁ (Equivalence.id a) (Equivalence.id a)
      (Equivalence.id a).hom (Equivalence.id a).hom :=
  EquivDressedEq₁.of_homs_mid _ _

#print axioms IsoDressedEq₂.of_eq
#print axioms IsoDressedEq₂.to_eq
#print axioms IsoDressedEq₂.refl_iff_eq
#print axioms IsoDressedEq₂.symm
#print axioms IsoDressedEq₂.trans
#print axioms IsoDressedEq₂.vcomp
#print axioms IsoDressedEq₂.bicategoricalComp
#print axioms IsoDressedEq₂.hcomp
#print axioms IsoDressedEq₂.of_iso
#print axioms IsoDressedEq₂.whiskerRight
#print axioms IsoDressedEq₂.whiskerLeft
#print axioms IsoDressedEq₂.cancelR
#print axioms IsoDressedEq₂.cancelL
#print axioms EquivDressedEq₁.of_homs_mid

end CategoryTheory.Bicategory.DressedEqTests
