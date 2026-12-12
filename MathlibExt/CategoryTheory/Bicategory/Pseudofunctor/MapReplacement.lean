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

public import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
public import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Replacing the arrow map of a native pseudofunctor

An actual family of isomorphisms from the arrow values of a native
pseudofunctor to prescribed new values transports its entire structure.
The top-cell map is conjugation by these same isomorphisms. Identity and
composition comparisons retain the original comparisons and both
whiskers of the prescribed isomorphisms.

All native laws below are derived from the original pseudofunctor and
the actual isomorphisms. No law concerning the resulting pseudofunctor
is an input.
-/

@[expose] public section

namespace CategoryTheory.Pseudofunctor

open Category Bicategory

universe uB vB wB uC vC wC

variable {B : Type uB} [Bicategory.{wB, vB} B]
  {C : Type uC} [Bicategory.{wC, vC} C]
  (F : B ⥤ᵖ C)
  (m : ∀ {a b : B}, (a ⟶ b) → (F.obj a ⟶ F.obj b))
  (I : ∀ {a b : B} (f : a ⟶ b), F.map f ≅ m f)

/-- The actual original top cell is transported by the same chosen endpoint isomorphisms. -/
def replacementMap₂ {a b : B} {f g : a ⟶ b} (η : f ⟶ g) : m f ⟶ m g :=
  (I f).inv ≫ F.map₂ η ≫ (I g).hom

/-- The identity comparison retains the original comparison after the exact
new-value isomorphism. -/
def replacementMapId (a : B) : m (𝟙 a) ≅ 𝟙 (F.obj a) :=
  (I (𝟙 a)).symm ≪≫ F.mapId a

/-- The compositor retains the original compositor and both chosen one-cell isomorphisms. -/
def replacementMapComp {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    m (f ≫ g) ≅ m f ≫ m g :=
  (I (f ≫ g)).symm ≪≫ F.mapComp f g ≪≫
    whiskerRightIso (I f) (F.map g) ≪≫ whiskerLeftIso (m f) (I g)

/-- The transported top-cell action retains the actual identity. -/
theorem replacementMap₂_id {a b : B} (f : a ⟶ b) :
    replacementMap₂ F m I (𝟙 f) = 𝟙 (m f) := by
  simp [replacementMap₂]

/-- The transported action retains vertical composition by actual inverse cancellation. -/
theorem replacementMap₂_comp {a b : B} {f g h : a ⟶ b}
    (η : f ⟶ g) (θ : g ⟶ h) :
    replacementMap₂ F m I (η ≫ θ) =
      replacementMap₂ F m I η ≫ replacementMap₂ F m I θ := by
  simp [replacementMap₂, Category.assoc]

/-- Left whiskering uses the transported compositor and the same chosen isomorphisms. -/
theorem replacementMap₂_whisker_left {a b c : B} (f : a ⟶ b)
    {g h : b ⟶ c} (η : g ⟶ h) :
    replacementMap₂ F m I (f ◁ η) =
      (replacementMapComp F m I f g).hom ≫
        m f ◁ replacementMap₂ F m I η ≫ (replacementMapComp F m I f h).inv := by
  dsimp only [replacementMap₂, replacementMapComp]
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv]
  rw [F.map₂_whisker_left]
  bicategory_nf
  all_goals simp [← comp_whiskerRight, ← whiskerLeft_comp, Category.assoc]
  rw [← Bicategory.whisker_exchange_assoc (I f).hom (F.map₂ η)]
  simp only [Bicategory.hom_inv_whiskerRight_assoc]

/-- Right whiskering is transported through the other actual endpoint isomorphism. -/
theorem replacementMap₂_whisker_right {a b c : B} {f g : a ⟶ b}
    (η : f ⟶ g) (h : b ⟶ c) :
    replacementMap₂ F m I (η ▷ h) =
      (replacementMapComp F m I f h).hom ≫
        replacementMap₂ F m I η ▷ m h ≫ (replacementMapComp F m I g h).inv := by
  dsimp only [replacementMap₂, replacementMapComp]
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv]
  rw [F.map₂_whisker_right]
  bicategory_nf
  all_goals simp [← comp_whiskerRight, ← whiskerLeft_comp, Category.assoc]
  rw [← Bicategory.whisker_exchange_assoc (I f).hom (I h).hom]
  simp only [Bicategory.hom_inv_whiskerRight_assoc]
  rw [← Bicategory.whisker_exchange_assoc (I g).hom (I h).inv]
  simp only [Bicategory.hom_inv_whiskerRight_assoc]
  rw [Bicategory.whisker_exchange_assoc (F.map₂ η) (I h).hom]
  simp only [Bicategory.whiskerLeft_hom_inv_assoc]

/-- The original associator law supplies the full transported native associator law. -/
theorem replacementMap₂_associator {a b c d : B}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    replacementMap₂ F m I (α_ f g h).hom =
      (replacementMapComp F m I (f ≫ g) h).hom ≫
        (replacementMapComp F m I f g).hom ▷ m h ≫
        (α_ (m f) (m g) (m h)).hom ≫
        m f ◁ (replacementMapComp F m I g h).inv ≫
        (replacementMapComp F m I f (g ≫ h)).inv := by
  dsimp only [replacementMap₂, replacementMapComp]
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv]
  rw [F.map₂_associator]
  bicategory_nf
  all_goals simp [← comp_whiskerRight, ← whiskerLeft_comp, Category.assoc]
  rw [← Bicategory.whisker_exchange_assoc (I (f ≫ g)).hom (I h).hom]
  simp only [Bicategory.hom_inv_whiskerRight_assoc]
  rw [Bicategory.whisker_exchange_assoc (F.mapComp f g).hom (I h).hom]
  rw [Bicategory.associator_naturality_left_assoc (I f).hom (F.map g) (m h)]
  rw [Bicategory.associator_naturality_right_assoc (F.map f) (F.map g) (I h).hom]
  rw [Bicategory.whisker_exchange_assoc (I f).hom (F.map g ◁ (I h).hom)]
  rw [← Bicategory.whiskerLeft_comp_assoc (m f) (F.map g ◁ (I h).hom)
    ((I g).hom ▷ m h)]
  rw [Bicategory.whisker_exchange (I g).hom (I h).hom]
  simp only [Bicategory.whiskerLeft_comp, Category.assoc,
    Bicategory.whiskerLeft_whiskerLeft_hom_inv_assoc,
    Bicategory.whiskerLeft_hom_inv_whiskerRight_assoc]
  rw [← Bicategory.whisker_exchange_assoc (I f).hom (F.mapComp g h).inv]
  simp only [Bicategory.hom_inv_whiskerRight_assoc]

/-- The complete left-unitor law retains the transported original identity comparison. -/
theorem replacementMap₂_left_unitor {a b : B} (f : a ⟶ b) :
    replacementMap₂ F m I (λ_ f).hom =
      (replacementMapComp F m I (𝟙 a) f).hom ≫
        (replacementMapId F m I a).hom ▷ m f ≫ (λ_ (m f)).hom := by
  dsimp only [replacementMap₂, replacementMapComp, replacementMapId]
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv]
  rw [F.map₂_left_unitor]
  bicategory_nf
  all_goals simp [← comp_whiskerRight, ← whiskerLeft_comp, Category.assoc]
  rw [← Bicategory.whisker_exchange_assoc (I (𝟙 a)).hom (I f).hom]
  simp only [Bicategory.hom_inv_whiskerRight_assoc]
  rw [Bicategory.whisker_exchange_assoc (F.mapId a).hom (I f).hom]
  rw [Bicategory.leftUnitor_naturality]

/-- The complete right-unitor law uses the same actual comparison at the opposite endpoint. -/
theorem replacementMap₂_right_unitor {a b : B} (f : a ⟶ b) :
    replacementMap₂ F m I (ρ_ f).hom =
      (replacementMapComp F m I f (𝟙 b)).hom ≫
        m f ◁ (replacementMapId F m I b).hom ≫ (ρ_ (m f)).hom := by
  dsimp only [replacementMap₂, replacementMapComp, replacementMapId]
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv]
  rw [F.map₂_right_unitor]
  bicategory_nf
  all_goals simp [← comp_whiskerRight, ← whiskerLeft_comp, Category.assoc]
  rw [← Bicategory.whisker_exchange_assoc (I f).hom (F.mapId b).hom]
  rw [Bicategory.rightUnitor_naturality]

/-- The actual native pseudofunctor with prescribed arrow values and their chosen isomorphisms. -/
def replaceMapViaIso : B ⥤ᵖ C where
  obj := F.obj
  map := m
  map₂ := replacementMap₂ F m I
  map₂_id := replacementMap₂_id F m I
  map₂_comp := replacementMap₂_comp F m I
  mapId := replacementMapId F m I
  mapComp := replacementMapComp F m I
  map₂_whisker_left := replacementMap₂_whisker_left F m I
  map₂_whisker_right := replacementMap₂_whisker_right F m I
  map₂_associator := replacementMap₂_associator F m I
  map₂_left_unitor := replacementMap₂_left_unitor F m I
  map₂_right_unitor := replacementMap₂_right_unitor F m I

/-- The replacement retains the exact original object map. -/
@[simp] theorem replaceMapViaIso_obj (a : B) : (replaceMapViaIso F m I).obj a = F.obj a := rfl

/-- Its one-cell value is the prescribed value, with no output-law assumption. -/
@[simp] theorem replaceMapViaIso_map {a b : B} (f : a ⟶ b) :
    (replaceMapViaIso F m I).map f = m f := rfl

/-- The full identity comparison is the original comparison with its chosen new-value bookend. -/
@[simp] theorem replaceMapViaIso_mapId (a : B) :
    (replaceMapViaIso F m I).mapId a = (I (𝟙 a)).symm ≪≫ F.mapId a := rfl

/-- The full compositor retains both actual chosen endpoint isomorphisms. -/
@[simp] theorem replaceMapViaIso_mapComp {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    (replaceMapViaIso F m I).mapComp f g = (I (f ≫ g)).symm ≪≫ F.mapComp f g ≪≫
      whiskerRightIso (I f) (F.map g) ≪≫ whiskerLeftIso (m f) (I g) := rfl

/-- Successive actual value gauges retain the same complete compositor as their composed gauge. -/
theorem replaceMapViaIso_mapComp_trans
    (n : ∀ {a b : B}, (a ⟶ b) → (F.obj a ⟶ F.obj b))
    (J : ∀ {a b : B} (f : a ⟶ b), m f ≅ n f)
    {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    (replaceMapViaIso F n (fun f => I f ≪≫ J f)).mapComp f g =
      (replaceMapViaIso (replaceMapViaIso F m I) n J).mapComp f g := by
  simp only [replaceMapViaIso_mapComp]
  dsimp only [replaceMapViaIso, replacementMapComp]
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv]
  bicategory_nf
  all_goals simp [← comp_whiskerRight, ← whiskerLeft_comp, Category.assoc]
  simp only [Bicategory.whiskerLeft_comp, Category.assoc]
  rw [← Bicategory.whisker_exchange_assoc (J f).hom (I g).hom]

/-- Successive actual gauges preserve exactly the same identity cap as their composed gauge. -/
theorem replaceMapViaIso_mapId_trans
    (n : ∀ {a b : B}, (a ⟶ b) → (F.obj a ⟶ F.obj b))
    (J : ∀ {a b : B} (f : a ⟶ b), m f ≅ n f) (a : B) :
    (replaceMapViaIso F n (fun f => I f ≪≫ J f)).mapId a =
      (replaceMapViaIso (replaceMapViaIso F m I) n J).mapId a := by
  change (I (𝟙 a) ≪≫ J (𝟙 a)).symm ≪≫ F.mapId a =
    (J (𝟙 a)).symm ≪≫ ((I (𝟙 a)).symm ≪≫ F.mapId a)
  rw [Iso.trans_symm, Iso.trans_assoc]

end CategoryTheory.Pseudofunctor

#print axioms CategoryTheory.Pseudofunctor.replaceMapViaIso
#print axioms CategoryTheory.Pseudofunctor.replacementMap₂_associator
