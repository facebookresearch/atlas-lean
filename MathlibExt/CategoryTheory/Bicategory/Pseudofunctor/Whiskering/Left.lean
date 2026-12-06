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

/-!
# Left whiskering of strong transformations by pseudofunctors

Given `F : A ⥤ᵖ B` and a strong transformation `η : G ⟶ H` between
pseudofunctors `B ⥤ᵖ C`, this file builds `pfWhiskerLeft F η : F.comp G ⟶ F.comp H`
and its modification-level version `pfWhiskerLeftMod`. Left whiskering is
strictly functorial at the 2- and 3-cell level.

## Main definitions

* `CategoryTheory.Pseudofunctor.pfWhiskerLeft`
* `CategoryTheory.Pseudofunctor.pfWhiskerLeftMod`

## Main results

* Strict functoriality:
  `pfWhiskerLeft_one`, `pfWhiskerLeft_vcomp`,
  `pfWhiskerLeftMod_id`, `pfWhiskerLeftMod_comp`.

## Implementation notes

`Pseudofunctor.comp` does not reduce at `instances` transparency, which can
silently disable the simp set on any goal mentioning a composite. The `rfl`
normalisers `comp_obj'`, `comp_map'`, `comp_map₂'`,
`comp_mapComp_hom_component`, `comp_mapComp_inv_component` restore it.
Coherence obligations are stated as auxiliary lemmas with reduced types and
then fed to the `def`.

Mathematical provenance: Gurski *An algebraic theory of tricategories*, Crans,
and Schommer-Pries. Whiskering follows the standard bicategorical calculus.
-/

@[expose] public section

namespace CategoryTheory

open Bicategory
open scoped Pseudofunctor.StrongTrans

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

namespace Pseudofunctor

section CompNormalisers

variable {A₁ : Type u₁} [Bicategory.{w₁, v₁} A₁]
variable {B₁ : Type u₂} [Bicategory.{w₂, v₂} B₁]
variable {C₁ : Type u₃} [Bicategory.{w₃, v₃} C₁]

/-! `Pseudofunctor.comp` does not reduce at `instances` transparency.
These `rfl` lemmas unblock `simp` and related tactics. -/

@[simp]
lemma comp_obj' (F : A₁ ⥤ᵖ B₁) (K : B₁ ⥤ᵖ C₁) (a : A₁) :
    (F.comp K).obj a = K.obj (F.obj a) :=
  rfl

@[simp]
lemma comp_map' (F : A₁ ⥤ᵖ B₁) (K : B₁ ⥤ᵖ C₁) {a b : A₁} (f : a ⟶ b) :
    (F.comp K).map f = K.map (F.map f) :=
  rfl

@[simp]
lemma comp_map₂' (F : A₁ ⥤ᵖ B₁) (K : B₁ ⥤ᵖ C₁) {a b : A₁} {f g : a ⟶ b}
    (η : f ⟶ g) : (F.comp K).map₂ η = K.map₂ (F.map₂ η) :=
  rfl

/-- Forward compositor of a composite pseudofunctor, exposed without unfolding
either pseudofunctor structure. -/
@[simp]
lemma comp_mapComp_hom_component (F : A₁ ⥤ᵖ B₁) (K : B₁ ⥤ᵖ C₁) {a b c : A₁}
    (f : a ⟶ b) (g : b ⟶ c) :
    ((F.comp K).mapComp f g).hom =
      K.map₂ (F.mapComp f g).hom ≫ (K.mapComp (F.map f) (F.map g)).hom :=
  rfl

/-- Inverse compositor of a composite pseudofunctor. -/
@[simp]
lemma comp_mapComp_inv_component (F : A₁ ⥤ᵖ B₁) (K : B₁ ⥤ᵖ C₁) {a b c : A₁}
    (f : a ⟶ b) (g : b ⟶ c) :
    ((F.comp K).mapComp f g).inv =
      (K.mapComp (F.map f) (F.map g)).inv ≫ K.map₂ (F.mapComp f g).inv :=
  rfl

end CompNormalisers

section Left

variable {A₁ : Type u₁} [Bicategory.{w₁, v₁} A₁]
variable {B₁ : Type u₂} [Bicategory.{w₂, v₂} B₁]
variable {C₁ : Type u₃} [Bicategory.{w₃, v₃} C₁]

open StrongTrans

variable (F : A₁ ⥤ᵖ B₁) {G H : B₁ ⥤ᵖ C₁} (η : G ⟶ H)

/-- Auxiliary coherence for the identity law of left whiskering.
Stated with reduced type so that it is type-correct at `instances`
transparency and usable as a field. -/
lemma pfWhiskerLeft_id' (a : A₁) :
    (η.naturality (F.map (𝟙 a))).hom ≫
        η.app (F.obj a) ◁ (H.map₂ (F.mapId a).hom ≫ (H.mapId (F.obj a)).hom) =
      (G.map₂ (F.mapId a).hom ≫ (G.mapId (F.obj a)).hom) ▷ η.app (F.obj a) ≫
        (λ_ (η.app (F.obj a))).hom ≫ (ρ_ (η.app (F.obj a))).inv := by
  have h := η.naturality_naturality (F.mapId a).hom
  have h2 := η.naturality_id (F.obj a)
  simp only [Bicategory.whiskerLeft_comp, Bicategory.comp_whiskerRight, ← Category.assoc]
  rw [← h, Category.assoc, h2]
  simp

/-- Auxiliary coherence for the composition law of left whiskering. -/
lemma pfWhiskerLeft_comp' {a b c : A₁} (f : a ⟶ b) (g : b ⟶ c) :
    (η.naturality (F.map (f ≫ g))).hom ≫
        η.app (F.obj a) ◁ (H.map₂ (F.mapComp f g).hom ≫ (H.mapComp (F.map f) (F.map g)).hom) =
      (G.map₂ (F.mapComp f g).hom ≫ (G.mapComp (F.map f) (F.map g)).hom) ▷ η.app (F.obj c) ≫
        (α_ _ _ _).hom ≫ G.map (F.map f) ◁ (η.naturality (F.map g)).hom ≫
        (α_ _ _ _).inv ≫ (η.naturality (F.map f)).hom ▷ H.map (F.map g) ≫ (α_ _ _ _).hom := by
  have h := η.naturality_naturality (F.mapComp f g).hom
  have h2 := η.naturality_comp (F.map f) (F.map g)
  simp only [Bicategory.whiskerLeft_comp, Bicategory.comp_whiskerRight, ← Category.assoc]
  rw [← h, Category.assoc, h2]
  simp

/-- Whiskering a strong transformation on the left by a pseudofunctor, `F ◫ η`. -/
@[simps]
def pfWhiskerLeft : F.comp G ⟶ F.comp H where
  app a := η.app (F.obj a)
  naturality f := η.naturality (F.map f)
  naturality_naturality θ := η.naturality_naturality (F.map₂ θ)
  naturality_id a := pfWhiskerLeft_id' F η a
  naturality_comp f g := pfWhiskerLeft_comp' F η f g

end Left

section Mod

variable {A₂ : Type u₁} [Bicategory.{w₁, v₁} A₂]
variable {B₂ : Type u₂} [Bicategory.{w₂, v₂} B₂]
variable {C₂ : Type u₃} [Bicategory.{w₃, v₃} C₂]

variable (F : A₂ ⥤ᵖ B₂) {G H : B₂ ⥤ᵖ C₂} {η θ : G ⟶ H}

/-- Whiskering a modification on the left by a pseudofunctor. -/
def pfWhiskerLeftMod (Γ : η ⟶ θ) : pfWhiskerLeft F η ⟶ pfWhiskerLeft F θ :=
  ⟨{ app a := Γ.as.app (F.obj a)
     naturality f := Γ.as.naturality (F.map f) }⟩

@[simp]
lemma pfWhiskerLeftMod_app (Γ : η ⟶ θ) (a : A₂) :
    (pfWhiskerLeftMod F Γ).as.app a = Γ.as.app (F.obj a) :=
  rfl

end Mod

section StrictFunctoriality

variable {A₂ : Type u₁} [Bicategory.{w₁, v₁} A₂]
variable {B₂ : Type u₂} [Bicategory.{w₂, v₂} B₂]
variable {C₂ : Type u₃} [Bicategory.{w₃, v₃} C₂]

@[simp]
lemma pfWhiskerLeft_one (F : A₂ ⥤ᵖ B₂) (G : B₂ ⥤ᵖ C₂) :
    pfWhiskerLeft F (𝟙 G) = 𝟙 (F.comp G) :=
  rfl

@[simp]
lemma pfWhiskerLeft_vcomp (F : A₂ ⥤ᵖ B₂) {G H K : B₂ ⥤ᵖ C₂} (θ : G ⟶ H) (θ' : H ⟶ K) :
    pfWhiskerLeft F (θ ≫ θ') = pfWhiskerLeft F θ ≫ pfWhiskerLeft F θ' :=
  rfl

@[simp]
lemma pfWhiskerLeftMod_id (F : A₂ ⥤ᵖ B₂) {G H : B₂ ⥤ᵖ C₂} (η : G ⟶ H) :
    pfWhiskerLeftMod F (𝟙 η) = 𝟙 (pfWhiskerLeft F η) :=
  rfl

@[simp]
lemma pfWhiskerLeftMod_comp (F : A₂ ⥤ᵖ B₂) {G H : B₂ ⥤ᵖ C₂} {η θ ι : G ⟶ H}
    (Γ : η ⟶ θ) (Δ : θ ⟶ ι) :
    pfWhiskerLeftMod F (Γ ≫ Δ) = pfWhiskerLeftMod F Γ ≫ pfWhiskerLeftMod F Δ :=
  rfl

end StrictFunctoriality

end Pseudofunctor

end CategoryTheory
