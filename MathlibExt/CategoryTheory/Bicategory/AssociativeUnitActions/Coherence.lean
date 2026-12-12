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

public import MathlibExt.CategoryTheory.Bicategory.AssociativeUnitActions
meta import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Naturality and associators for the canonical unit actions

The specified identity image stays fixed in the two naturality laws and the
three associator laws.
-/

@[expose] public section

namespace CategoryTheory.Bicategory.AssociativeUnitActions

open Bicategory
open scoped Bicategory

universe u v w

variable {B : Type u} [Bicategory.{w, v} B]

/-- Naturality of the left identity cap in a complete invertible two-cell. -/
theorem leftCanonical_natural {A C : B} {x : A ⟶ A} (u : x ≅ 𝟙 A) {f g : A ⟶ C} (i : f ≅ g) :
    whiskerLeftIso x i ≪≫ leftCanonical x u g = leftCanonical x u f ≪≫ i := by
  apply Iso.ext
  simp only [leftCanonical, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  rw [whisker_exchange_assoc, leftUnitor_naturality]

/-- Naturality of the right identity cap in a complete invertible two-cell. -/
theorem rightCanonical_natural {A C : B} {x : C ⟶ C} (u : x ≅ 𝟙 C) {f g : A ⟶ C} (i : f ≅ g) :
    whiskerRightIso i x ≪≫ rightCanonical x u g = rightCanonical x u f ≪≫ i := by
  apply Iso.ext
  simp only [rightCanonical, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  rw [← whisker_exchange_assoc, rightUnitor_naturality]

/-- The whole initial identity cap commutes with the actual associator. -/
theorem leftCanonical_assoc {A C D : B} {x : A ⟶ A} (u : x ≅ 𝟙 A) (f : A ⟶ C) (g : C ⟶ D) :
    (α_ x f g) ≪≫ leftCanonical x u (f ≫ g) = whiskerRightIso (leftCanonical x u f) g := by
  apply Iso.ext
  simp only [leftCanonical, Iso.trans_hom, whiskerRightIso_hom]
  bicategory

/-- The whole final identity cap commutes with the actual associator. -/
theorem rightCanonical_assoc {A C D : B} (f : A ⟶ C) (g : C ⟶ D) {x : D ⟶ D} (u : x ≅ 𝟙 D) :
    (α_ f g x) ≪≫ whiskerLeftIso f (rightCanonical x u g) = rightCanonical x u (f ≫ g) := by
  apply Iso.ext
  simp only [rightCanonical, Iso.trans_hom, whiskerLeftIso_hom]
  bicategory

/-- Both ways of removing the same intermediate identity side agree. -/
theorem middleCanonical_assoc {A C D : B} (f : A ⟶ C) {x : C ⟶ C} (u : x ≅ 𝟙 C) (g : C ⟶ D) :
    (α_ f x g) ≪≫ whiskerLeftIso f (leftCanonical x u g) = whiskerRightIso (rightCanonical x u f) g := by
  apply Iso.ext
  simp only [leftCanonical, rightCanonical, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

end CategoryTheory.Bicategory.AssociativeUnitActions
