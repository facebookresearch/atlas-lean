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

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Whiskering.Left
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Whiskering.Right.Basic
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Whiskering.Right.Coherence

/-!
# Horizontal composition of strong transformations and the interchanger

Given pseudofunctors `F F' : A ⥤ᵖ B` and `G G' : B ⥤ᵖ C`, strong transformations
`η : F ⟶ F'` and `θ : G ⟶ G'` admit two horizontal composites in the tricategory
`Bicat`. The two orders differ by whiskering on the left versus on the right,
and they are related by an invertible modification called the interchanger.
This is the cubical structure cell for the tricategory of bicategories.

The components of the interchanger are forced to be the naturality 2-cells of
`θ` at the components of `η`. Its modification axiom reduces to three
applications of naturality for `θ`: two `naturality_comp` instances framing a
single `naturality_naturality`.

## Main definitions

* `Pseudofunctor.hcomp` and `hcomp'` — the two horizontal composites
* `Pseudofunctor.hcompMod` and `hcompMod'` — action on 3-cells
* `Pseudofunctor.interchanger` — invertible modification `hcomp η θ ≅ hcomp' η θ`

## Implementation notes

`hcomp` and `hcomp'` are `abbrev` not `def` so that Mathlib's bicategorical
coherence class can unfold them. The interchanger naturality proof follows the
three-step outline from the reference implementation but is independently
authored here.
-/

@[expose] public section

namespace CategoryTheory

open Bicategory
open scoped Pseudofunctor.StrongTrans

namespace Pseudofunctor

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

variable {A : Type u₁} [Bicategory.{w₁, v₁} A]
variable {B : Type u₂} [Bicategory.{w₂, v₂} B]
variable {C : Type u₃} [Bicategory.{w₃, v₃} C]
variable {F F' : A ⥤ᵖ B} {G G' : B ⥤ᵖ C}

/-- Horizontal composite whiskering on the right first. Reducible alias so
coherence can see through. -/
abbrev hcomp (η : F ⟶ F') (θ : G ⟶ G') : F.comp G ⟶ F'.comp G' :=
  pfWhiskerRight η G ≫ pfWhiskerLeft F' θ

/-- Horizontal composite whiskering on the left first. -/
abbrev hcomp' (η : F ⟶ F') (θ : G ⟶ G') : F.comp G ⟶ F'.comp G' :=
  pfWhiskerLeft F θ ≫ pfWhiskerRight η G'

@[simp, nolint simpNF] lemma hcomp_app (η : F ⟶ F') (θ : G ⟶ G') (a : A) :
    (hcomp η θ).app a = G.map (η.app a) ≫ θ.app (F'.obj a) := rfl

@[simp, nolint simpNF] lemma hcomp'_app (η : F ⟶ F') (θ : G ⟶ G') (a : A) :
    (hcomp' η θ).app a = θ.app (F.obj a) ≫ G'.map (η.app a) := rfl

/-- Horizontal composite of 3-cells for the right-first order. -/
def hcompMod {η η' : F ⟶ F'} {θ θ' : G ⟶ G'} (Γ : η ⟶ η') (Δ : θ ⟶ θ') :
    hcomp η θ ⟶ hcomp η' θ' :=
  pfWhiskerRightMod G Γ ▷ pfWhiskerLeft F' θ ≫
    pfWhiskerRight η' G ◁ pfWhiskerLeftMod F' Δ

@[simp] lemma hcompMod_app {η η' : F ⟶ F'} {θ θ' : G ⟶ G'}
    (Γ : η ⟶ η') (Δ : θ ⟶ θ') (a : A) :
    (hcompMod Γ Δ).as.app a =
      G.map₂ (Γ.as.app a) ▷ θ.app (F'.obj a) ≫
        G.map (η'.app a) ◁ Δ.as.app (F'.obj a) := rfl

@[simp] lemma hcompMod_id (η : F ⟶ F') (θ : G ⟶ G') :
    hcompMod (𝟙 η) (𝟙 θ) = 𝟙 (hcomp η θ) := by
  ext a
  simp [hcompMod_app, pfWhiskerRight, pfWhiskerLeft]
  rfl

lemma hcompMod_comp {η η' η'' : F ⟶ F'} {θ θ' θ'' : G ⟶ G'}
    (Γ : η ⟶ η') (Γ' : η' ⟶ η'') (Δ : θ ⟶ θ') (Δ' : θ' ⟶ θ'') :
    hcompMod (Γ ≫ Γ') (Δ ≫ Δ') = hcompMod Γ Δ ≫ hcompMod Γ' Δ' := by
  ext a
  simp only [hcompMod_app, StrongTrans.homCategory_comp_as_app,
    PrelaxFunctor.map₂_comp, Bicategory.comp_whiskerRight,
    Bicategory.whiskerLeft_comp, Category.assoc]
  rw [← Bicategory.whisker_exchange_assoc]
  exact (Category.assoc _ _ _).symm

/-- Auxiliary naturality equation for the interchanger. The proof uses three
facts about `θ` in order: naturality along `F.map f` then `η.app b`,
naturality_naturality along `η.naturality f`, and naturality along
`η.app a` then `F'.map f`. -/
lemma interchanger_nat (η : F ⟶ F') (θ : G ⟶ G') {a b : A} (f : a ⟶ b) :
    G.map (F.map f) ◁ (θ.naturality (η.app b)).hom ≫
      ((α_ (G.map (F.map f)) (θ.app (F.obj b)) (G'.map (η.app b))).inv ≫
        (θ.naturality (F.map f)).hom ▷ G'.map (η.app b) ≫
        (α_ (θ.app (F.obj a)) (G'.map (F.map f)) (G'.map (η.app b))).hom ≫
        θ.app (F.obj a) ◁ (rwNat η G' f).hom ≫
        (α_ (θ.app (F.obj a)) (G'.map (η.app a)) (G'.map (F'.map f))).inv) =
    ((α_ (G.map (F.map f)) (G.map (η.app b)) (θ.app (F'.obj b))).inv ≫
        (rwNat η G f).hom ▷ θ.app (F'.obj b) ≫
        (α_ (G.map (η.app a)) (G.map (F'.map f)) (θ.app (F'.obj b))).hom ≫
        G.map (η.app a) ◁ (θ.naturality (F'.map f)).hom ≫
        (α_ (G.map (η.app a)) (θ.app (F'.obj a)) (G'.map (F'.map f))).inv) ≫
      (θ.naturality (η.app a)).hom ▷ G'.map (F'.map f) := by
  have h₁ := θ.naturality_comp (F.map f) (η.app b)
  have h₂ := θ.naturality_comp (η.app a) (F'.map f)
  have h₃ := θ.naturality_naturality (η.naturality f).hom
  simp only [rwNat, Iso.trans_hom, Iso.symm_hom, map₂Iso_hom', Category.assoc]
  rw [← Iso.cancel_iso_hom_left
    (whiskerRightIso (G.mapComp (F.map f) (η.app b)) (θ.app (F'.obj b)) ≪≫
      α_ (G.map (F.map f)) (G.map (η.app b)) (θ.app (F'.obj b)))]
  simp only [Iso.trans_hom, Bicategory.whiskerRightIso_hom, Category.assoc]
  have step : _ = (G.map₂ (η.naturality f).hom ▷ θ.app (F'.obj b) ≫
        (θ.naturality (η.app a ≫ F'.map f)).hom) ≫
        θ.app (F.obj a) ◁ (G'.mapComp (η.app a) (F'.map f)).hom := calc
    _ = (θ.naturality (F.map f ≫ η.app b)).hom ≫
          θ.app (F.obj a) ◁ (G'.mapComp (F.map f) (η.app b)).hom ≫
          θ.app (F.obj a) ◁ ((G'.mapComp (F.map f) (η.app b)).inv ≫
            G'.map₂ (η.naturality f).hom ≫ (G'.mapComp (η.app a) (F'.map f)).hom) := by
          rw [θ.naturality_comp_assoc (F.map f) (η.app b)]
    _ = ((θ.naturality (F.map f ≫ η.app b)).hom ≫
          θ.app (F.obj a) ◁ G'.map₂ (η.naturality f).hom) ≫
          θ.app (F.obj a) ◁ (G'.mapComp (η.app a) (F'.map f)).hom := by
          simp only [← Bicategory.whiskerLeft_comp, Iso.hom_inv_id_assoc, Category.assoc]
    _ = _ := by rw [h₃]
  rw [reassoc_of% step, θ.naturality_comp_assoc (η.app a) (F'.map f)]
  simp only [Bicategory.comp_whiskerRight, Category.assoc,
    Iso.hom_inv_id_assoc, Bicategory.hom_inv_whiskerRight_assoc]
  bicategory

/-- The interchanger invertible modification between the two horizontal orders.
Its components are forced to be `θ.naturality (η.app a)`. -/
def interchanger (η : F ⟶ F') (θ : G ⟶ G') : hcomp η θ ≅ hcomp' η θ :=
  StrongTrans.isoMk (fun a => θ.naturality (η.app a))
    (fun {_ _} f => interchanger_nat η θ f)

@[simp] lemma interchanger_hom_app (η : F ⟶ F') (θ : G ⟶ G') (a : A) :
    (interchanger η θ).hom.as.app a = (θ.naturality (η.app a)).hom := rfl

@[simp] lemma interchanger_inv_app (η : F ⟶ F') (θ : G ⟶ G') (a : A) :
    (interchanger η θ).inv.as.app a = (θ.naturality (η.app a)).inv := rfl

/-- Horizontal composite of 3-cells for the left-first order. -/
def hcompMod' {η η' : F ⟶ F'} {θ θ' : G ⟶ G'} (Γ : η ⟶ η') (Δ : θ ⟶ θ') :
    hcomp' η θ ⟶ hcomp' η' θ' :=
  pfWhiskerLeftMod F Δ ▷ pfWhiskerRight η G' ≫
    pfWhiskerLeft F θ' ◁ pfWhiskerRightMod G' Γ

@[simp] lemma hcompMod'_app {η η' : F ⟶ F'} {θ θ' : G ⟶ G'}
    (Γ : η ⟶ η') (Δ : θ ⟶ θ') (a : A) :
    (hcompMod' Γ Δ).as.app a =
      Δ.as.app (F.obj a) ▷ G'.map (η.app a) ≫
        θ'.app (F.obj a) ◁ G'.map₂ (Γ.as.app a) := rfl

lemma interchanger_naturality_app {η η' : F ⟶ F'} {θ θ' : G ⟶ G'}
    (Γ : η ⟶ η') (Δ : θ ⟶ θ') (a : A) :
    (G.map₂ (Γ.as.app a) ▷ θ.app (F'.obj a) ≫
        G.map (η'.app a) ◁ Δ.as.app (F'.obj a)) ≫
      (θ'.naturality (η'.app a)).hom =
    (θ.naturality (η.app a)).hom ≫
      (Δ.as.app (F.obj a) ▷ G'.map (η.app a) ≫
        θ'.app (F.obj a) ◁ G'.map₂ (Γ.as.app a)) := by
  rw [Category.assoc, Δ.as.naturality (η'.app a), ← Category.assoc,
    θ.naturality_naturality (Γ.as.app a), Category.assoc,
    Bicategory.whisker_exchange]

lemma interchanger_naturality {η η' : F ⟶ F'} {θ θ' : G ⟶ G'}
    (Γ : η ⟶ η') (Δ : θ ⟶ θ') :
    hcompMod Γ Δ ≫ (interchanger η' θ').hom =
      (interchanger η θ).hom ≫ hcompMod' Γ Δ := by
  ext a
  exact interchanger_naturality_app Γ Δ a

set_option linter.unusedSimpArgs false in
private lemma hcompMod_left_id {η η' : F ⟶ F'} (Γ : η ⟶ η') (θ : G ⟶ G') :
    hcompMod Γ (𝟙 θ) = pfWhiskerRightMod G Γ ▷ pfWhiskerLeft F' θ := by
  ext a
  simp [hcompMod_app, pfWhiskerRightMod_app, pfWhiskerLeft, pfWhiskerRight]
  rfl

set_option linter.unusedSimpArgs false in
private lemma hcompMod'_left_id {η η' : F ⟶ F'} (Γ : η ⟶ η') (θ : G ⟶ G') :
    hcompMod' Γ (𝟙 θ) = pfWhiskerLeft F θ ◁ pfWhiskerRightMod G' Γ := by
  ext a
  simp [hcompMod'_app, pfWhiskerRightMod_app, pfWhiskerLeft, pfWhiskerRight]
  rfl

set_option linter.unusedSimpArgs false in
private lemma hcompMod_right_id (η : F ⟶ F') {θ θ' : G ⟶ G'} (Δ : θ ⟶ θ') :
    hcompMod (F:=F) (G:=G) (G':=G') (𝟙 η) Δ =
      pfWhiskerRight η G ◁ pfWhiskerLeftMod F' Δ := by
  ext a
  simp [hcompMod_app, pfWhiskerLeftMod_app, pfWhiskerRight, pfWhiskerLeft]
  rfl

set_option linter.unusedSimpArgs false in
private lemma hcompMod'_right_id (η : F ⟶ F') {θ θ' : G ⟶ G'} (Δ : θ ⟶ θ') :
    hcompMod' (F:=F) (𝟙 η) Δ = pfWhiskerLeftMod F Δ ▷ pfWhiskerRight η G' := by
  ext a
  simp [hcompMod'_app, pfWhiskerLeftMod_app, pfWhiskerRightMod_app,
    pfWhiskerLeft, pfWhiskerRight]
  rfl

/-- Compatibility corollary of `interchanger_naturality`: right modification is identity. -/
lemma interchanger_nat_left {η η' : F ⟶ F'} (Γ : η ⟶ η') (θ : G ⟶ G') :
    (pfWhiskerRightMod G Γ ▷ pfWhiskerLeft F' θ) ≫ (interchanger η' θ).hom =
      (interchanger η θ).hom ≫ (pfWhiskerLeft F θ ◁ pfWhiskerRightMod G' Γ) := by
  have h := interchanger_naturality (F:=F) (G:=G) (G':=G') Γ (𝟙 θ)
  rw [hcompMod_left_id Γ θ, hcompMod'_left_id Γ θ] at h
  exact h

/-- Compatibility corollary of `interchanger_naturality`: left modification is identity. -/
lemma interchanger_nat_right (η : F ⟶ F') {θ θ' : G ⟶ G'} (Δ : θ ⟶ θ') :
    (pfWhiskerRight η G ◁ pfWhiskerLeftMod F' Δ) ≫ (interchanger η θ').hom =
      (interchanger η θ).hom ≫ (pfWhiskerLeftMod F Δ ▷ pfWhiskerRight η G') := by
  have h := interchanger_naturality (F:=F) (η:=η) (η':=η) (G:=G) (G':=G') (𝟙 η) Δ
  rw [hcompMod_right_id η Δ, hcompMod'_right_id η Δ] at h
  exact h

end Pseudofunctor

end CategoryTheory
