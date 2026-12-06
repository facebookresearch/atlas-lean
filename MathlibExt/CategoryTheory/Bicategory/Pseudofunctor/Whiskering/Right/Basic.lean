/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author : @toskua, Avocado
-/
module

public import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Whiskering.Left
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Map2Iso


/-!
# Right whiskering of strong transformations by pseudofunctors

Given `η : F ⟶ G` between pseudofunctors `A ⥤ᵖ B` and `H : B ⥤ᵖ C`, this file
builds `pfWhiskerRight η H : F.comp H ⟶ G.comp H` and its modification-level
version `pfWhiskerRightMod`, with strict functoriality of the modification
assignment.

## Main definitions

* `CategoryTheory.Pseudofunctor.pfWhiskerRight`
* `CategoryTheory.Pseudofunctor.pfWhiskerRightMod`
* `CategoryTheory.Pseudofunctor.pfWhiskerRightFunctor`

## Main results

* Strict functoriality of the modification assignment:
  `pfWhiskerRightMod_id`, `pfWhiskerRightMod_comp`.

Mathematical provenance: Gurski *An algebraic theory of tricategories*, Crans,
and Schommer-Pries. Right whiskering uses `map₂Iso` to expose the naturality
isomorphism and preserves identities up to `mapId`.
-/

@[expose] public section

namespace CategoryTheory

open Bicategory
open scoped Pseudofunctor.StrongTrans

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

namespace Pseudofunctor

section Helpers

/-- `(F.map₂Iso e).hom` is `F.map₂ e.hom`; a `rfl` lemma to expose
definitional equality that `simp` cannot see through `map₂Iso` packaging. -/
lemma map₂Iso_hom' {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u₂} [Bicategory.{w₂, v₂} B]
    (K : A ⥤ᵖ B) {x y : A} {f g : x ⟶ y} (e : f ≅ g) :
    (K.map₂Iso e).hom = K.map₂ e.hom :=
  rfl

/-- Rearrangement of `mapComp_assoc_right_hom`, used in right-whiskering
composition proof. -/
@[reassoc]
lemma mapCompSwap {B : Type u₂} [Bicategory.{w₂, v₂} B] {C : Type u₃} [Bicategory.{w₃, v₃} C]
    (K : B ⥤ᵖ C) {x y z w : B} (p : x ⟶ y) (q : y ⟶ z) (r : z ⟶ w) :
    (K.mapComp p (q ≫ r)).inv ≫ K.map₂ (α_ p q r).inv ≫ (K.mapComp (p ≫ q) r).hom =
      K.map p ◁ (K.mapComp q r).hom ≫ (α_ (K.map p) (K.map q) (K.map r)).inv ≫
        (K.mapComp p q).inv ▷ K.map r := by
  rw [← cancel_epi (K.mapComp p (q ≫ r)).hom]
  simp only [Iso.hom_inv_id_assoc, K.mapComp_assoc_right_hom_assoc]
  simp

end Helpers

section Right

variable {A₁ : Type u₁} [Bicategory.{w₁, v₁} A₁]
variable {B₁ : Type u₂} [Bicategory.{w₂, v₂} B₁]
variable {C₁ : Type u₃} [Bicategory.{w₃, v₃} C₁]

open StrongTrans

variable {F G : A₁ ⥤ᵖ B₁} (η : F ⟶ G) (H : B₁ ⥤ᵖ C₁)

/-- Naturality isomorphism of `pfWhiskerRight`. -/
abbrev rwNat {a b : A₁} (f : a ⟶ b) :
    H.map (F.map f) ≫ H.map (η.app b) ≅ H.map (η.app a) ≫ H.map (G.map f) :=
  (H.mapComp (F.map f) (η.app b)).symm ≪≫ H.map₂Iso (η.naturality f) ≪≫
    H.mapComp (η.app a) (G.map f)

/-- Auxiliary naturality coherence for right whiskering. -/
lemma pfWhiskerRight_nat {a b : A₁} {f g : a ⟶ b} (θ : f ⟶ g) :
    H.map₂ (F.map₂ θ) ▷ H.map (η.app b) ≫ (rwNat η H g).hom =
      (rwNat η H f).hom ≫ H.map (η.app a) ◁ H.map₂ (G.map₂ θ) := by
  have key := η.naturality_naturality θ
  simp only [rwNat, Iso.trans_hom, Iso.symm_hom, map₂Iso_hom']
  rw [← cancel_epi (H.mapComp (F.map f) (η.app b)).hom,
      ← cancel_mono (H.mapComp (η.app a) (G.map g)).inv]
  simp only [Category.assoc, Iso.hom_inv_id, Iso.hom_inv_id_assoc, Category.comp_id]
  rw [← H.map₂_whisker_right_assoc, ← H.map₂_whisker_left, ← H.map₂_comp, ← H.map₂_comp, key]

/-- Auxiliary identity coherence for right whiskering. -/
lemma pfWhiskerRight_id' (a : A₁) :
    (rwNat η H (𝟙 a)).hom ≫
        H.map (η.app a) ◁ (H.map₂ (G.mapId a).hom ≫ (H.mapId (G.obj a)).hom) =
      (H.map₂ (F.mapId a).hom ≫ (H.mapId (F.obj a)).hom) ▷ H.map (η.app a) ≫
        (λ_ (H.map (η.app a))).hom ≫ (ρ_ (H.map (η.app a))).inv := by
  have keyB : (η.naturality (𝟙 a)).hom ≫ (η.app a ◁ (G.mapId a).hom) ≫ (ρ_ (η.app a)).hom =
      ((F.mapId a).hom ▷ η.app a) ≫ (λ_ (η.app a)).hom := by
    rw [← Category.assoc, η.naturality_id a]
    simp
  have key := congrArg (fun u => H.map₂ u) keyB
  simp only [PrelaxFunctor.map₂_comp, H.map₂_whisker_left, H.map₂_whisker_right,
    H.map₂_left_unitor, H.map₂_right_unitor, Category.assoc, Iso.inv_hom_id_assoc] at key
  simp only [rwNat, Iso.trans_hom, Iso.symm_hom, map₂Iso_hom',
    Bicategory.whiskerLeft_comp, Bicategory.comp_whiskerRight, Category.assoc]
  rw [← cancel_mono (ρ_ (H.map (η.app a))).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← cancel_epi (H.mapComp (F.map (𝟙 a)) (η.app a)).hom]
  simp only [Iso.hom_inv_id_assoc]
  exact key

/-- Auxiliary composition coherence for right whiskering. -/
lemma pfWhiskerRight_comp' {a b c : A₁} (f : a ⟶ b) (g : b ⟶ c) :
    (rwNat η H (f ≫ g)).hom ≫
        H.map (η.app a) ◁ (H.map₂ (G.mapComp f g).hom ≫ (H.mapComp (G.map f) (G.map g)).hom) =
      (H.map₂ (F.mapComp f g).hom ≫ (H.mapComp (F.map f) (F.map g)).hom) ▷ H.map (η.app c) ≫
        (α_ _ _ _).hom ≫ H.map (F.map f) ◁ (rwNat η H g).hom ≫ (α_ _ _ _).inv ≫
          (rwNat η H f).hom ▷ H.map (G.map g) ≫ (α_ _ _ _).hom := by
  have key := congrArg (fun u => H.map₂ u) (η.naturality_comp f g)
  simp only [PrelaxFunctor.map₂_comp, H.map₂_whisker_left, H.map₂_whisker_right,
    H.map₂_associator, Category.assoc, Iso.inv_hom_id_assoc] at key
  simp only [rwNat, Iso.trans_hom, Iso.symm_hom, map₂Iso_hom',
    Bicategory.whiskerLeft_comp, Bicategory.comp_whiskerRight, Category.assoc]
  rw [← cancel_epi (H.mapComp (F.map (f ≫ g)) (η.app c)).hom,
      ← cancel_mono (H.map (η.app a) ◁ (H.mapComp (G.map f) (G.map g)).inv),
      ← cancel_mono (H.mapComp (η.app a) (G.map f ≫ G.map g)).inv]
  simp only [Iso.hom_inv_id_assoc, Category.assoc, ← Bicategory.whiskerLeft_comp,
    Iso.hom_inv_id, Category.comp_id]
  rw [H.mapCompSwap_assoc (F.map f) (η.app b) (G.map g)] at key
  exact key

/-- Whiskering a strong transformation on the right by a pseudofunctor, `η ◫ H`. -/
@[simps]
def pfWhiskerRight : F.comp H ⟶ G.comp H where
  app a := H.map (η.app a)
  naturality f := rwNat η H f
  naturality_naturality θ := pfWhiskerRight_nat η H θ
  naturality_id a := pfWhiskerRight_id' η H a
  naturality_comp f g := pfWhiskerRight_comp' η H f g

end Right

section Mod

variable {A₂ : Type u₁} [Bicategory.{w₁, v₁} A₂]
variable {B₂ : Type u₂} [Bicategory.{w₂, v₂} B₂]
variable {C₂ : Type u₃} [Bicategory.{w₃, v₃} C₂]

variable {F G : A₂ ⥤ᵖ B₂} {η θ : F ⟶ G} (H : B₂ ⥤ᵖ C₂)

/-- Auxiliary naturality for right whiskering of modifications. -/
lemma pfWhiskerRightMod_nat (Γ : η ⟶ θ) {a b : A₂} (f : a ⟶ b) :
    H.map (F.map f) ◁ H.map₂ (Γ.as.app b) ≫ (rwNat θ H f).hom =
      (rwNat η H f).hom ≫ H.map₂ (Γ.as.app a) ▷ H.map (G.map f) := by
  have key := Γ.as.naturality f
  simp only [rwNat, Iso.trans_hom, Iso.symm_hom, map₂Iso_hom']
  rw [← cancel_epi (H.mapComp (F.map f) (η.app b)).hom,
      ← cancel_mono (H.mapComp (θ.app a) (G.map f)).inv]
  simp only [Category.assoc, Iso.hom_inv_id, Iso.hom_inv_id_assoc, Category.comp_id]
  rw [← H.map₂_whisker_left_assoc, ← H.map₂_whisker_right, ← H.map₂_comp, ← H.map₂_comp, key]

/-- Whiskering a modification on the right by a pseudofunctor. -/
def pfWhiskerRightMod (Γ : η ⟶ θ) : pfWhiskerRight η H ⟶ pfWhiskerRight θ H :=
  ⟨{ app a := H.map₂ (Γ.as.app a)
     naturality f := pfWhiskerRightMod_nat H Γ f }⟩

@[simp]
lemma pfWhiskerRightMod_app (Γ : η ⟶ θ) (a : A₂) :
    (pfWhiskerRightMod H Γ).as.app a = H.map₂ (Γ.as.app a) :=
  rfl

end Mod

section StrictFunctorialityRight

variable {A₂ : Type u₁} [Bicategory.{w₁, v₁} A₂]
variable {B₂ : Type u₂} [Bicategory.{w₂, v₂} B₂]
variable {C₂ : Type u₃} [Bicategory.{w₃, v₃} C₂]

@[simp]
lemma pfWhiskerRightMod_id {F G : A₂ ⥤ᵖ B₂} (η : F ⟶ G) (H : B₂ ⥤ᵖ C₂) :
    pfWhiskerRightMod H (𝟙 η) = 𝟙 (pfWhiskerRight η H) := by
  ext a
  change H.map₂ (𝟙 _) = 𝟙 _
  simp

@[simp]
lemma pfWhiskerRightMod_comp {F G : A₂ ⥤ᵖ B₂} {η θ ι : F ⟶ G} (Γ : η ⟶ θ) (Δ : θ ⟶ ι)
    (H : B₂ ⥤ᵖ C₂) :
    pfWhiskerRightMod H (Γ ≫ Δ) = pfWhiskerRightMod H Γ ≫ pfWhiskerRightMod H Δ := by
  ext a
  change H.map₂ (_ ≫ _) = H.map₂ _ ≫ H.map₂ _
  simp

/-- Right whiskering is a functor on each category of strong transformations. -/
def pfWhiskerRightFunctor (F G : A₂ ⥤ᵖ B₂) (H : B₂ ⥤ᵖ C₂) :
    (F ⟶ G) ⥤ (F.comp H ⟶ G.comp H) where
  obj η := pfWhiskerRight η H
  map Γ := pfWhiskerRightMod H Γ
  map_id η := pfWhiskerRightMod_id η H
  map_comp Γ Δ := pfWhiskerRightMod_comp Γ Δ H

end StrictFunctorialityRight

section PseudoFunctoriality

open StrongTrans

variable {A₃ : Type u₁} [Bicategory.{w₁, v₁} A₃] {B₃ : Type u₂} [Bicategory.{w₂, v₂} B₃]
variable {C₃ : Type u₃} [Bicategory.{w₃, v₃} C₃]

/-- `H.map₂` of an inverse left unitor, expressed with `H`'s constraints. -/
lemma map₂_leftUnitor_inv_comp (H : B₃ ⥤ᵖ C₃) {x y : B₃} (u : x ⟶ y) :
    H.map₂ (λ_ u).inv ≫ (H.mapComp (𝟙 x) u).hom ≫ (H.mapId x).hom ▷ H.map u =
      (λ_ (H.map u)).inv := by
  rw [H.map₂_leftUnitor_inv]
  simp [leftUnitorRHS]

variable (F : A₃ ⥤ᵖ B₃) (H : B₃ ⥤ᵖ C₃)

lemma pfWhiskerRight_one_nat {a b : A₃} (f : a ⟶ b) :
    H.map (F.map f) ◁ (H.mapId (F.obj b)).hom ≫
        ((ρ_ (H.map (F.map f))).hom ≫ (λ_ (H.map (F.map f))).inv) =
      ((H.mapComp (F.map f) (𝟙 (F.obj b))).inv ≫
        H.map₂ ((ρ_ (F.map f)).hom ≫ (λ_ (F.map f)).inv) ≫
        (H.mapComp (𝟙 (F.obj a)) (F.map f)).hom) ≫
      (H.mapId (F.obj a)).hom ▷ H.map (F.map f) := by
  simp only [PrelaxFunctor.map₂_comp, H.map₂_right_unitor, Category.assoc,
    H.map₂_leftUnitor_inv_comp, Iso.inv_hom_id_assoc]

/-- `pfWhiskerRight - H` preserves identities up to `H.mapId`. -/
def pfWhiskerRightOne : pfWhiskerRight (𝟙 F) H ≅ 𝟙 (F.comp H) :=
  StrongTrans.isoMk (fun a => H.mapId (F.obj a)) (fun {_ _} f => pfWhiskerRight_one_nat F H f)

@[simp] lemma pfWhiskerRightOne_hom_app (a : A₃) :
    (pfWhiskerRightOne F H).hom.as.app a = (H.mapId (F.obj a)).hom := rfl

@[simp] lemma pfWhiskerRightOne_inv_app (a : A₃) :
    (pfWhiskerRightOne F H).inv.as.app a = (H.mapId (F.obj a)).inv := rfl

end PseudoFunctoriality

end Pseudofunctor

end CategoryTheory
