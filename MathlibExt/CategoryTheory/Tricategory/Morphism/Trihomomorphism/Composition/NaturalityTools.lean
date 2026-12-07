/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


/-
Author: @toskua
Contributor: Avocado
-/

module

public import MathlibExt.CategoryTheory.Bicategory.Pasting.EndpointIsoCongruence

import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
public import MathlibExt.CategoryTheory.Bicategory.DressedEq
public import MathlibExt.CategoryTheory.Bicategory.Pasting.Naturality
public import MathlibExt.CategoryTheory.Tricategory.Basic
public import MathlibExt.CategoryTheory.Tricategory.Duality.HEqSplit
public import MathlibExt.CategoryTheory.Tricategory.Morphism.Trihomomorphism.Cells

/-!
# Generic naturality tools

Reusable composition, reassociation, heterogeneous transport, and tensor-whisker
lemmas for tricategory formalization.
-/

@[expose] public section

namespace CategoryTheory

namespace Bicategory

open TricategoryStruct

universe wB vB uB

/-- Vertical composition of two naturality squares. -/
theorem twoStepNaturality {B : Type uB} [Bicategory.{wB, vB} B]
    {a₀ a₁ b₀ b₁ : B} {X : a₀ ⟶ a₁} {Y : b₀ ⟶ b₁}
    {A₀ B₀ C₀ : a₀ ⟶ b₀} {A₁ B₁ C₁ : a₁ ⟶ b₁}
    (nA : X ≫ A₁ ⟶ A₀ ≫ Y) (nB : X ≫ B₁ ⟶ B₀ ≫ Y)
    (nC : X ≫ C₁ ⟶ C₀ ≫ Y)
    (i₀ : A₀ ⟶ B₀) (i₁ : A₁ ⟶ B₁)
    (j₀ : B₀ ⟶ C₀) (j₁ : B₁ ⟶ C₁)
    (hi : nA ≫ (i₀ ▷ Y) = (X ◁ i₁) ≫ nB)
    (hj : nB ≫ (j₀ ▷ Y) = (X ◁ j₁) ≫ nC) :
    nA ≫ ((i₀ ≫ j₀) ▷ Y) = (X ◁ (i₁ ≫ j₁)) ≫ nC := by
  calc
    _ = (nA ≫ (i₀ ▷ Y)) ≫ (j₀ ▷ Y) := by
      simp only [Bicategory.comp_whiskerRight, Category.assoc]
    _ = ((X ◁ i₁) ≫ nB) ≫ (j₀ ▷ Y) := by rw [hi]
    _ = (X ◁ i₁) ≫ (nB ≫ (j₀ ▷ Y)) := by simp only [Category.assoc]
    _ = (X ◁ i₁) ≫ ((X ◁ j₁) ≫ nC) := by rw [hj]
    _ = _ := by simp only [Bicategory.whiskerLeft_comp, Category.assoc]

/-- Vertical composition of three naturality squares. -/
theorem threeStepNaturality {B : Type uB} [Bicategory.{wB, vB} B]
    {a₀ a₁ b₀ b₁ : B} {X : a₀ ⟶ a₁} {Y : b₀ ⟶ b₁}
    {A₀ B₀ C₀ D₀ : a₀ ⟶ b₀} {A₁ B₁ C₁ D₁ : a₁ ⟶ b₁}
    (nA : X ≫ A₁ ⟶ A₀ ≫ Y) (nB : X ≫ B₁ ⟶ B₀ ≫ Y)
    (nC : X ≫ C₁ ⟶ C₀ ≫ Y) (nD : X ≫ D₁ ⟶ D₀ ≫ Y)
    (i₀ : A₀ ⟶ B₀) (i₁ : A₁ ⟶ B₁)
    (j₀ : B₀ ⟶ C₀) (j₁ : B₁ ⟶ C₁)
    (k₀ : C₀ ⟶ D₀) (k₁ : C₁ ⟶ D₁)
    (hi : nA ≫ (i₀ ▷ Y) = (X ◁ i₁) ≫ nB)
    (hj : nB ≫ (j₀ ▷ Y) = (X ◁ j₁) ≫ nC)
    (hk : nC ≫ (k₀ ▷ Y) = (X ◁ k₁) ≫ nD) :
    nA ≫ (((i₀ ≫ j₀) ≫ k₀) ▷ Y) =
      (X ◁ ((i₁ ≫ j₁) ≫ k₁)) ≫ nD := by
  calc
    _ = (nA ≫ (i₀ ▷ Y)) ≫ (j₀ ▷ Y) ≫ (k₀ ▷ Y) := by
      simp only [Bicategory.comp_whiskerRight, Category.assoc]
    _ = ((X ◁ i₁) ≫ nB) ≫ (j₀ ▷ Y) ≫ (k₀ ▷ Y) := by rw [hi]
    _ = (X ◁ i₁) ≫ ((nB ≫ (j₀ ▷ Y)) ≫ (k₀ ▷ Y)) := by
      simp only [Category.assoc]
    _ = (X ◁ i₁) ≫ (((X ◁ j₁) ≫ nC) ≫ (k₀ ▷ Y)) := by rw [hj]
    _ = (X ◁ i₁) ≫ (X ◁ j₁) ≫ (nC ≫ (k₀ ▷ Y)) := by
      simp only [Category.assoc]
    _ = (X ◁ i₁) ≫ (X ◁ j₁) ≫ (X ◁ k₁) ≫ nD := by rw [hk]
    _ = _ := by
      simp only [Bicategory.whiskerLeft_comp, Category.assoc]

/-- Vertical composition of four naturality squares. -/
theorem fourStepNaturality {B : Type uB} [Bicategory.{wB, vB} B]
    {a₀ a₁ b₀ b₁ : B} {X : a₀ ⟶ a₁} {Y : b₀ ⟶ b₁}
    {A₀ B₀ C₀ D₀ E₀ : a₀ ⟶ b₀} {A₁ B₁ C₁ D₁ E₁ : a₁ ⟶ b₁}
    (nA : X ≫ A₁ ⟶ A₀ ≫ Y) (nB : X ≫ B₁ ⟶ B₀ ≫ Y)
    (nC : X ≫ C₁ ⟶ C₀ ≫ Y) (nD : X ≫ D₁ ⟶ D₀ ≫ Y)
    (nE : X ≫ E₁ ⟶ E₀ ≫ Y)
    (i₀ : A₀ ⟶ B₀) (i₁ : A₁ ⟶ B₁)
    (j₀ : B₀ ⟶ C₀) (j₁ : B₁ ⟶ C₁)
    (k₀ : C₀ ⟶ D₀) (k₁ : C₁ ⟶ D₁)
    (l₀ : D₀ ⟶ E₀) (l₁ : D₁ ⟶ E₁)
    (hi : nA ≫ (i₀ ▷ Y) = (X ◁ i₁) ≫ nB)
    (hj : nB ≫ (j₀ ▷ Y) = (X ◁ j₁) ≫ nC)
    (hk : nC ≫ (k₀ ▷ Y) = (X ◁ k₁) ≫ nD)
    (hl : nD ≫ (l₀ ▷ Y) = (X ◁ l₁) ≫ nE) :
    nA ≫ ((((i₀ ≫ j₀) ≫ k₀) ≫ l₀) ▷ Y) =
      (X ◁ (((i₁ ≫ j₁) ≫ k₁) ≫ l₁)) ≫ nE := by
  have h₃ := threeStepNaturality nA nB nC nD i₀ i₁ j₀ j₁ k₀ k₁ hi hj hk
  calc
    _ = (nA ≫ (((i₀ ≫ j₀) ≫ k₀) ▷ Y)) ≫ (l₀ ▷ Y) := by
      simp only [Bicategory.comp_whiskerRight, Category.assoc]
    _ = (((X ◁ ((i₁ ≫ j₁) ≫ k₁)) ≫ nD)) ≫ (l₀ ▷ Y) := by rw [h₃]
    _ = (X ◁ ((i₁ ≫ j₁) ≫ k₁)) ≫ (nD ≫ (l₀ ▷ Y)) := by
      simp only [Category.assoc]
    _ = (X ◁ ((i₁ ≫ j₁) ≫ k₁)) ≫ ((X ◁ l₁) ≫ nE) := by rw [hl]
    _ = _ := by
      simp only [Bicategory.whiskerLeft_comp, Category.assoc]

/-- Convert naturality of isomorphism homs to naturality of their inverses. -/
theorem isoNaturalityInv {B : Type uB} [Bicategory.{wB, vB} B]
    {a₀ a₁ b₀ b₁ : B} {X : a₀ ⟶ a₁} {Y : b₀ ⟶ b₁}
    {A₀ B₀ : a₀ ⟶ b₀} {A₁ B₁ : a₁ ⟶ b₁}
    (nA : X ≫ A₁ ⟶ A₀ ≫ Y) (nB : X ≫ B₁ ⟶ B₀ ≫ Y)
    (i₀ : A₀ ≅ B₀) (i₁ : A₁ ≅ B₁)
    (h : nA ≫ (i₀.hom ▷ Y) = (X ◁ i₁.hom) ≫ nB) :
    nB ≫ (i₀.inv ▷ Y) = (X ◁ i₁.inv) ≫ nA := by
  calc
    _ = ((X ◁ i₁.inv) ≫ (X ◁ i₁.hom)) ≫ nB ≫ (i₀.inv ▷ Y) := by
      simp only [← Bicategory.whiskerLeft_comp, i₁.inv_hom_id,
        Bicategory.whiskerLeft_id, Category.id_comp]
    _ = (X ◁ i₁.inv) ≫ ((X ◁ i₁.hom) ≫ nB) ≫ (i₀.inv ▷ Y) := by
      simp only [Category.assoc]
    _ = (X ◁ i₁.inv) ≫ (nA ≫ (i₀.hom ▷ Y)) ≫ (i₀.inv ▷ Y) := by
      rw [h]
    _ = _ := by
      simp only [Category.assoc, ← Bicategory.comp_whiskerRight,
        i₀.hom_inv_id, Bicategory.id_whiskerRight, Category.comp_id]

/-- Naturality of the forward associator between three pasted factors. -/
theorem threeFactorReassocNaturality
    {B : Type uB} [Bicategory.{wB, vB} B]
    {s₀ s₁ s₂ s₃ s₄ t₁ t₂ t₃ : B}
    {X : s₀ ⟶ s₁} {Y : t₃ ⟶ s₄}
    {A₁ : s₁ ⟶ s₂} {A₀ : s₀ ⟶ t₁} {W : t₁ ⟶ s₂}
    {B₁ : s₂ ⟶ s₃} {B₀ : t₁ ⟶ t₂} {V : t₂ ⟶ s₃}
    {C₁ : s₃ ⟶ s₄} {C₀ : t₂ ⟶ t₃}
    (nA : X ≫ A₁ ≅ A₀ ≫ W)
    (nB : W ≫ B₁ ≅ B₀ ≫ V)
    (nC : V ≫ C₁ ≅ C₀ ≫ Y) :
    (Bicategory.twoFactorNaturalityIso
        (Bicategory.twoFactorNaturalityIso nA nB) nC).hom ≫
        ((α_ A₀ B₀ C₀).hom ▷ Y) =
      (X ◁ (α_ A₁ B₁ C₁).hom) ≫
        (Bicategory.twoFactorNaturalityIso nA
          (Bicategory.twoFactorNaturalityIso nB nC)).hom := by
  have hInv := Bicategory.twoFactorNaturalityIso_assoc nA nB nC
  have h := isoNaturalityInv
    (Bicategory.twoFactorNaturalityIso nA
      (Bicategory.twoFactorNaturalityIso nB nC)).hom
    (Bicategory.twoFactorNaturalityIso
      (Bicategory.twoFactorNaturalityIso nA nB) nC).hom
    (α_ A₀ B₀ C₀).symm (α_ A₁ B₁ C₁).symm
    (by simpa only [Iso.symm_hom] using hInv)
  simpa only [Iso.symm_inv] using h

/-- Heterogeneous congruence for left whiskering a 2-cell. -/
theorem whiskerLeftCell_heq {H : Type uB} [Bicategory.{wB, vB} H]
    {X Y Z X' Y' Z' : H} (hX : X = X') (hY : Y = Y') (hZ : Z = Z')
    {p : X ⟶ Y} {p' : X' ⟶ Y'} (hp : HEq p p')
    {f g : Y ⟶ Z} {f' g' : Y' ⟶ Z'} (hf : HEq f f') (hg : HEq g g')
    {c : f ⟶ g} {c' : f' ⟶ g'} (hc : HEq c c') :
    HEq (p ◁ c) (p' ◁ c') := by
  subst hX
  subst hY
  subst hZ
  cases hp
  cases hf
  cases hg
  cases hc
  rfl

/-- Heterogeneous congruence for right whiskering a 2-cell. -/
theorem whiskerRightCell_heq {H : Type uB} [Bicategory.{wB, vB} H]
    {X Y Z X' Y' Z' : H} (hX : X = X') (hY : Y = Y') (hZ : Z = Z')
    {f g : X ⟶ Y} {f' g' : X' ⟶ Y'} (hf : HEq f f') (hg : HEq g g')
    {c : f ⟶ g} {c' : f' ⟶ g'} (hc : HEq c c')
    {p : Y ⟶ Z} {p' : Y' ⟶ Z'} (hp : HEq p p') :
    HEq (c ▷ p) (c' ▷ p') := by
  subst hX
  subst hY
  subst hZ
  cases hf
  cases hg
  cases hc
  cases hp
  rfl


end Bicategory
end CategoryTheory

namespace CategoryTheory.TricategoryStruct

open Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans

universe xV wV vV uV

/-- The hom of associator left naturality at a composite left 2-cell,
expanded componentwise after rebasing the corresponding product-category
composite. -/
def assocNatLCompHomRebased
    {V : Type uV} [TricategoryData.{xV, wV, vV, uV} V]
    {a b c d : V} {A₀ A₁ A₂ : a ⟶ b}
    (p : A₀ ⟶ A₁) (q : A₁ ⟶ A₂) (B : b ⟶ c) (D : c ⟶ d) :
    (((p ≫ q) ▷ₜ B) ▷ₜ D) ≫ TricategoryData.assoc₂ A₂ B D ⟶
      TricategoryData.assoc₂ A₀ B D ≫ ((p ≫ q) ▷ₜ (B ≫ D)) := by
  let assoc := (TricategoryData.associator (B := V)
    (a := a) (b := b) (c := c) (d := d)).hom
  let p₃ : (A₀, B, D) ⟶ (A₁, B, D) := (p, 𝟙 B, 𝟙 D)
  let q₃ : (A₁, B, D) ⟶ (A₂, B, D) := (q, 𝟙 B, 𝟙 D)
  let pq₃ : (A₀, B, D) ⟶ (A₂, B, D) := (p ≫ q, 𝟙 B, 𝟙 D)
  let e : p₃ ≫ q₃ ≅ pq₃ :=
    Iso.prod (Iso.refl (p ≫ q))
      (Iso.prod (λ_ (𝟙 B)) (λ_ (𝟙 D)))
  let corrL : (compR a b c d).map pq₃ ≅
      ((p ≫ q) ▷ₜ (B ≫ D)) :=
    (comp' (B := V) (a := a) (b := b) (c := d)).map₂Iso
      (show
        ((p ≫ q, 𝟙 B ▷ₜ D) :
          (A₀, B ≫ D) ⟶ (A₂, B ≫ D)) ≅
            ((p ≫ q, 𝟙 (B ≫ D)) :
              (A₀, B ≫ D) ⟶ (A₂, B ≫ D)) from
        (Iso.refl (p ≫ q)).prod (whiskerRightId B D))
  exact
    ((compL a b c d).map₂ e.inv ▷ assoc.app (A₂, B, D)) ≫
    (((compL a b c d).mapComp p₃ q₃).hom ▷ assoc.app (A₂, B, D)) ≫
    (α_ ((compL a b c d).map p₃) ((compL a b c d).map q₃)
        (assoc.app (A₂, B, D))).hom ≫
    ((compL a b c d).map p₃ ◁ (assoc.naturality q₃).hom) ≫
    (α_ ((compL a b c d).map p₃) (assoc.app (A₁, B, D))
        ((compR a b c d).map q₃)).inv ≫
    ((assoc.naturality p₃).hom ▷ (compR a b c d).map q₃) ≫
    (α_ (assoc.app (A₀, B, D)) ((compR a b c d).map p₃)
        ((compR a b c d).map q₃)).hom ≫
    (assoc.app (A₀, B, D) ◁ ((compR a b c d).mapComp p₃ q₃).inv) ≫
    (assoc.app (A₀, B, D) ◁ (compR a b c d).map₂ e.hom) ≫
    (assoc.app (A₀, B, D) ◁ corrL.hom)

set_option backward.isDefEq.respectTransparency false in
/-- Associator left naturality at `p ≫ q` is its componentwise rebased
spelling. -/
theorem assocNatL_comp_hom_rebased
    {V : Type uV} [TricategoryData.{xV, wV, vV, uV} V]
    {a b c d : V} {A₀ A₁ A₂ : a ⟶ b}
    (p : A₀ ⟶ A₁) (q : A₁ ⟶ A₂) (B : b ⟶ c) (D : c ⟶ d) :
    (TricategoryData.assocNatL (p ≫ q) B D).hom =
      assocNatLCompHomRebased p q B D := by
  unfold assocNatLCompHomRebased
  let assoc := (TricategoryData.associator (B := V)
    (a := a) (b := b) (c := c) (d := d)).hom
  let p₃ : (A₀, B, D) ⟶ (A₁, B, D) := (p, 𝟙 B, 𝟙 D)
  let q₃ : (A₁, B, D) ⟶ (A₂, B, D) := (q, 𝟙 B, 𝟙 D)
  let pq₃ : (A₀, B, D) ⟶ (A₂, B, D) := (p ≫ q, 𝟙 B, 𝟙 D)
  let e : p₃ ≫ q₃ ≅ pq₃ :=
    Iso.prod (Iso.refl (p ≫ q))
      (Iso.prod (λ_ (𝟙 B)) (λ_ (𝟙 D)))
  let corrL : (compR a b c d).map pq₃ ≅
      ((p ≫ q) ▷ₜ (B ≫ D)) :=
    (comp' (B := V) (a := a) (b := b) (c := d)).map₂Iso
      (show
        ((p ≫ q, 𝟙 B ▷ₜ D) :
          (A₀, B ≫ D) ⟶ (A₂, B ≫ D)) ≅
            ((p ≫ q, 𝟙 (B ≫ D)) :
              (A₀, B ≫ D) ⟶ (A₂, B ≫ D)) from
        (Iso.refl (p ≫ q)).prod (whiskerRightId B D))
  change (assoc.naturality pq₃).hom ≫
      (assoc.app (A₀, B, D) ◁ corrL.hom) = _
  rw [Pseudofunctor.StrongTrans.naturality_naturality_hom assoc e,
    Pseudofunctor.StrongTrans.naturality_comp_hom assoc p₃ q₃]
  simp only [Category.assoc]
  dsimp only [assoc, p₃, q₃, e, corrL]

/-- The hom of associator middle naturality at a composite middle 2-cell,
expanded componentwise after rebasing the corresponding product-category
composite. -/
def assocNatMCompHomRebased
    {V : Type uV} [TricategoryData.{xV, wV, vV, uV} V]
    {a b c d : V} (A : a ⟶ b) {B₀ B₁ B₂ : b ⟶ c}
    (p : B₀ ⟶ B₁) (q : B₁ ⟶ B₂) (D : c ⟶ d) :
    ((A ◁ₜ (p ≫ q)) ▷ₜ D) ≫ TricategoryData.assoc₂ A B₂ D ⟶
      TricategoryData.assoc₂ A B₀ D ≫ (A ◁ₜ ((p ≫ q) ▷ₜ D)) :=
  ((compL a b c d).map₂
      (show
        (((𝟙 A, p, 𝟙 D) :
            ((A, B₀, D) : Hom₃ V a b c d) ⟶ (A, B₁, D)) ≫
          ((𝟙 A, q, 𝟙 D) :
            ((A, B₁, D) : Hom₃ V a b c d) ⟶ (A, B₂, D))) ≅
            ((𝟙 A, p ≫ q, 𝟙 D) :
              ((A, B₀, D) : Hom₃ V a b c d) ⟶ (A, B₂, D)) from
        Iso.prod (λ_ (𝟙 A))
          (Iso.prod (Iso.refl (p ≫ q)) (λ_ (𝟙 D)))).inv ▷
      (TricategoryData.associator (B := V)
        (a := a) (b := b) (c := c) (d := d)).hom.app (A, B₂, D)) ≫
  (((compL a b c d).mapComp
        ((𝟙 A, p, 𝟙 D) :
          ((A, B₀, D) : Hom₃ V a b c d) ⟶ (A, B₁, D))
        ((𝟙 A, q, 𝟙 D) :
          ((A, B₁, D) : Hom₃ V a b c d) ⟶ (A, B₂, D))).hom ▷
      (TricategoryData.associator (B := V)
        (a := a) (b := b) (c := c) (d := d)).hom.app (A, B₂, D)) ≫
  (α_ ((compL a b c d).map
        ((𝟙 A, p, 𝟙 D) :
          ((A, B₀, D) : Hom₃ V a b c d) ⟶ (A, B₁, D)))
      ((compL a b c d).map
        ((𝟙 A, q, 𝟙 D) :
          ((A, B₁, D) : Hom₃ V a b c d) ⟶ (A, B₂, D)))
      ((TricategoryData.associator (B := V)
        (a := a) (b := b) (c := c) (d := d)).hom.app (A, B₂, D))).hom ≫
  ((compL a b c d).map
      ((𝟙 A, p, 𝟙 D) :
        ((A, B₀, D) : Hom₃ V a b c d) ⟶ (A, B₁, D)) ◁
      ((TricategoryData.associator (B := V)
        (a := a) (b := b) (c := c) (d := d)).hom.naturality
          ((𝟙 A, q, 𝟙 D) :
            ((A, B₁, D) : Hom₃ V a b c d) ⟶ (A, B₂, D))).hom) ≫
  (α_ ((compL a b c d).map
        ((𝟙 A, p, 𝟙 D) :
          ((A, B₀, D) : Hom₃ V a b c d) ⟶ (A, B₁, D)))
      ((TricategoryData.associator (B := V)
        (a := a) (b := b) (c := c) (d := d)).hom.app (A, B₁, D))
      ((compR a b c d).map
        ((𝟙 A, q, 𝟙 D) :
          ((A, B₁, D) : Hom₃ V a b c d) ⟶ (A, B₂, D)))).inv ≫
  (((TricategoryData.associator (B := V)
        (a := a) (b := b) (c := c) (d := d)).hom.naturality
          ((𝟙 A, p, 𝟙 D) :
            ((A, B₀, D) : Hom₃ V a b c d) ⟶ (A, B₁, D))).hom ▷
      (compR a b c d).map
        ((𝟙 A, q, 𝟙 D) :
          ((A, B₁, D) : Hom₃ V a b c d) ⟶ (A, B₂, D))) ≫
  (α_ ((TricategoryData.associator (B := V)
        (a := a) (b := b) (c := c) (d := d)).hom.app (A, B₀, D))
      ((compR a b c d).map
        ((𝟙 A, p, 𝟙 D) :
          ((A, B₀, D) : Hom₃ V a b c d) ⟶ (A, B₁, D)))
      ((compR a b c d).map
        ((𝟙 A, q, 𝟙 D) :
          ((A, B₁, D) : Hom₃ V a b c d) ⟶ (A, B₂, D)))).hom ≫
  ((TricategoryData.associator (B := V)
      (a := a) (b := b) (c := c) (d := d)).hom.app (A, B₀, D) ◁
      ((compR a b c d).mapComp
        ((𝟙 A, p, 𝟙 D) :
          ((A, B₀, D) : Hom₃ V a b c d) ⟶ (A, B₁, D))
        ((𝟙 A, q, 𝟙 D) :
          ((A, B₁, D) : Hom₃ V a b c d) ⟶ (A, B₂, D))).inv) ≫
  ((TricategoryData.associator (B := V)
      (a := a) (b := b) (c := c) (d := d)).hom.app (A, B₀, D) ◁
    (compR a b c d).map₂
      (show
        (((𝟙 A, p, 𝟙 D) :
            ((A, B₀, D) : Hom₃ V a b c d) ⟶ (A, B₁, D)) ≫
          ((𝟙 A, q, 𝟙 D) :
            ((A, B₁, D) : Hom₃ V a b c d) ⟶ (A, B₂, D))) ≅
            ((𝟙 A, p ≫ q, 𝟙 D) :
              ((A, B₀, D) : Hom₃ V a b c d) ⟶ (A, B₂, D)) from
        Iso.prod (λ_ (𝟙 A))
          (Iso.prod (Iso.refl (p ≫ q)) (λ_ (𝟙 D)))).hom)

set_option backward.isDefEq.respectTransparency false in
/-- Associator middle naturality at `p ≫ q` is its componentwise rebased
spelling. -/
theorem assocNatM_comp_hom_rebased
    {V : Type uV} [TricategoryData.{xV, wV, vV, uV} V]
    {a b c d : V} (A : a ⟶ b) {B₀ B₁ B₂ : b ⟶ c}
    (p : B₀ ⟶ B₁) (q : B₁ ⟶ B₂) (D : c ⟶ d) :
    (TricategoryData.assocNatM A (p ≫ q) D).hom =
      assocNatMCompHomRebased A p q D := by
  unfold assocNatMCompHomRebased
  let assoc := (TricategoryData.associator (B := V)
    (a := a) (b := b) (c := c) (d := d)).hom
  let p₃ : (A, B₀, D) ⟶ (A, B₁, D) := (𝟙 A, p, 𝟙 D)
  let q₃ : (A, B₁, D) ⟶ (A, B₂, D) := (𝟙 A, q, 𝟙 D)
  let pq₃ : (A, B₀, D) ⟶ (A, B₂, D) := (𝟙 A, p ≫ q, 𝟙 D)
  let e : p₃ ≫ q₃ ≅ pq₃ :=
    Iso.prod (λ_ (𝟙 A))
      (Iso.prod (Iso.refl (p ≫ q)) (λ_ (𝟙 D)))
  change (assoc.naturality pq₃).hom = _
  rw [Pseudofunctor.StrongTrans.naturality_naturality_hom assoc e,
    Pseudofunctor.StrongTrans.naturality_comp_hom assoc p₃ q₃]
  simp only [Category.assoc]
  dsimp only [assoc, p₃, q₃, e]

/-- The hom of associator right naturality at a composite right 2-cell,
expanded componentwise after rebasing the corresponding product-category
composite. -/
def assocNatRCompHomRebased
    {V : Type uV} [TricategoryData.{xV, wV, vV, uV} V]
    {a b c d : V} (A : a ⟶ b) (B : b ⟶ c)
    {D₀ D₁ D₂ : c ⟶ d} (p : D₀ ⟶ D₁) (q : D₁ ⟶ D₂) :
    ((A ≫ B) ◁ₜ (p ≫ q)) ≫ TricategoryData.assoc₂ A B D₂ ⟶
      TricategoryData.assoc₂ A B D₀ ≫ (A ◁ₜ (B ◁ₜ (p ≫ q))) := by
  let assoc := (TricategoryData.associator (B := V)
    (a := a) (b := b) (c := c) (d := d)).hom
  let p₃ : (A, B, D₀) ⟶ (A, B, D₁) := (𝟙 A, 𝟙 B, p)
  let q₃ : (A, B, D₁) ⟶ (A, B, D₂) := (𝟙 A, 𝟙 B, q)
  let pq₃ : (A, B, D₀) ⟶ (A, B, D₂) := (𝟙 A, 𝟙 B, p ≫ q)
  let e : p₃ ≫ q₃ ≅ pq₃ :=
    Iso.prod (λ_ (𝟙 A))
      (Iso.prod (λ_ (𝟙 B)) (Iso.refl (p ≫ q)))
  let corrR : (compL a b c d).map pq₃ ≅
      ((A ≫ B) ◁ₜ (p ≫ q)) :=
    (comp' (B := V) (a := a) (b := c) (c := d)).map₂Iso
      (show
        ((𝟙 A ▷ₜ B, p ≫ q) :
          (A ≫ B, D₀) ⟶ (A ≫ B, D₂)) ≅
            ((𝟙 (A ≫ B), p ≫ q) :
              (A ≫ B, D₀) ⟶ (A ≫ B, D₂)) from
        (whiskerRightId A B).prod (Iso.refl (p ≫ q)))
  exact
    (corrR.inv ▷ assoc.app (A, B, D₂)) ≫
    ((compL a b c d).map₂ e.inv ▷ assoc.app (A, B, D₂)) ≫
    (((compL a b c d).mapComp p₃ q₃).hom ▷ assoc.app (A, B, D₂)) ≫
    (α_ ((compL a b c d).map p₃) ((compL a b c d).map q₃)
        (assoc.app (A, B, D₂))).hom ≫
    ((compL a b c d).map p₃ ◁ (assoc.naturality q₃).hom) ≫
    (α_ ((compL a b c d).map p₃) (assoc.app (A, B, D₁))
        ((compR a b c d).map q₃)).inv ≫
    ((assoc.naturality p₃).hom ▷ (compR a b c d).map q₃) ≫
    (α_ (assoc.app (A, B, D₀)) ((compR a b c d).map p₃)
        ((compR a b c d).map q₃)).hom ≫
    (assoc.app (A, B, D₀) ◁ ((compR a b c d).mapComp p₃ q₃).inv) ≫
    (assoc.app (A, B, D₀) ◁ (compR a b c d).map₂ e.hom)

set_option backward.isDefEq.respectTransparency false in
/-- Associator right naturality at `p ≫ q` is its componentwise rebased
spelling. -/
theorem assocNatR_comp_hom_rebased
    {V : Type uV} [TricategoryData.{xV, wV, vV, uV} V]
    {a b c d : V} (A : a ⟶ b) (B : b ⟶ c)
    {D₀ D₁ D₂ : c ⟶ d} (p : D₀ ⟶ D₁) (q : D₁ ⟶ D₂) :
    (TricategoryData.assocNatR A B (p ≫ q)).hom =
      assocNatRCompHomRebased A B p q := by
  unfold assocNatRCompHomRebased
  let assoc := (TricategoryData.associator (B := V)
    (a := a) (b := b) (c := c) (d := d)).hom
  let p₃ : (A, B, D₀) ⟶ (A, B, D₁) := (𝟙 A, 𝟙 B, p)
  let q₃ : (A, B, D₁) ⟶ (A, B, D₂) := (𝟙 A, 𝟙 B, q)
  let pq₃ : (A, B, D₀) ⟶ (A, B, D₂) := (𝟙 A, 𝟙 B, p ≫ q)
  let e : p₃ ≫ q₃ ≅ pq₃ :=
    Iso.prod (λ_ (𝟙 A))
      (Iso.prod (λ_ (𝟙 B)) (Iso.refl (p ≫ q)))
  let corrR : (compL a b c d).map pq₃ ≅
      ((A ≫ B) ◁ₜ (p ≫ q)) :=
    (comp' (B := V) (a := a) (b := c) (c := d)).map₂Iso
      (show
        ((𝟙 A ▷ₜ B, p ≫ q) :
          (A ≫ B, D₀) ⟶ (A ≫ B, D₂)) ≅
            ((𝟙 (A ≫ B), p ≫ q) :
              (A ≫ B, D₀) ⟶ (A ≫ B, D₂)) from
        (whiskerRightId A B).prod (Iso.refl (p ≫ q)))
  change (corrR.inv ▷ assoc.app (A, B, D₂)) ≫
      (assoc.naturality pq₃).hom = _
  rw [Pseudofunctor.StrongTrans.naturality_naturality_hom assoc e,
    Pseudofunctor.StrongTrans.naturality_comp_hom assoc p₃ q₃]
  simp only [Category.assoc]
  dsimp only [assoc, p₃, q₃, e, corrR]

/-- Naturality of right-whisker distribution over a two-factor pasting. -/
theorem whiskerRightComp_twoFactorNaturality
    {V : Type uV} [TricategoryData.{xV, wV, vV, uV} V]
    {a b c : V}
    {m₀ m₁ m₂ m₃ m₄ m₅ : a ⟶ b}
    {X : m₀ ⟶ m₁} {A₁ : m₁ ⟶ m₃} {A₀ : m₀ ⟶ m₂}
    {Y : m₂ ⟶ m₃} {B₁ : m₃ ⟶ m₅} {B₀ : m₂ ⟶ m₄}
    {Z : m₄ ⟶ m₅}
    (nA : X ≫ A₁ ≅ A₀ ≫ Y) (nB : Y ≫ B₁ ≅ B₀ ≫ Z)
    {h h' : b ⟶ c} (w : h ⟶ h') :
    (squareTensorRight (Bicategory.twoFactorNaturalityIso nA nB) w).hom ≫
        ((whiskerRightComp A₀ B₀ h).hom ▷ (Z ⊗ₜ w)) =
      ((X ⊗ₜ w) ◁ (whiskerRightComp A₁ B₁ h').hom) ≫
        (Bicategory.twoFactorNaturalityIso
          (squareTensorRight nA w) (squareTensorRight nB w)).hom := by
  let H := TricategoryStruct.comp' (a := a) (b := b) (c := c)
  let Xp : (m₀, h) ⟶ (m₁, h') := (X, w)
  let A₁p : (m₁, h') ⟶ (m₃, h') := (A₁, 𝟙 h')
  let A₀p : (m₀, h) ⟶ (m₂, h) := (A₀, 𝟙 h)
  let Yp : (m₂, h) ⟶ (m₃, h') := (Y, w)
  let B₁p : (m₃, h') ⟶ (m₅, h') := (B₁, 𝟙 h')
  let B₀p : (m₂, h) ⟶ (m₄, h) := (B₀, 𝟙 h)
  let Zp : (m₄, h) ⟶ (m₅, h') := (Z, w)
  let C₁p : (m₁, h') ⟶ (m₅, h') := (A₁ ≫ B₁, 𝟙 h')
  let C₀p : (m₀, h) ⟶ (m₄, h) := (A₀ ≫ B₀, 𝟙 h)
  let nAp : Xp ≫ A₁p ≅ A₀p ≫ Yp :=
    Iso.prod nA ((ρ_ w) ≪≫ (λ_ w).symm)
  let nBp : Yp ≫ B₁p ≅ B₀p ≫ Zp :=
    Iso.prod nB ((ρ_ w) ≪≫ (λ_ w).symm)
  let nABp : Xp ≫ C₁p ≅ C₀p ≫ Zp :=
    Iso.prod (Bicategory.twoFactorNaturalityIso nA nB)
      ((ρ_ w) ≪≫ (λ_ w).symm)
  let d₀ : C₀p ≅ A₀p ≫ B₀p :=
    Iso.prod (Iso.refl (A₀ ≫ B₀)) (λ_ (𝟙 h)).symm
  let d₁ : C₁p ≅ A₁p ≫ B₁p :=
    Iso.prod (Iso.refl (A₁ ≫ B₁)) (λ_ (𝟙 h')).symm
  let nRaw := Bicategory.twoFactorNaturalityIso
    (o₀ := (m₀, h)) (o₁ := (m₁, h')) (o₂ := (m₂, h))
    (o₃ := (m₃, h')) (o₄ := (m₄, h)) (o₅ := (m₅, h'))
    (X := Xp) (A' := A₁p) (A := A₀p) (Y := Yp)
    (B' := B₁p) (B₀ := B₀p) (Z := Zp) nAp nBp
  have hRebase :
      nABp.hom ≫ (d₀.hom ▷ Zp) =
        (Xp ◁ d₁.hom) ≫ nRaw.hom := by
    dsimp only [Xp, A₁p, A₀p, Yp, B₁p, B₀p, Zp, C₁p, C₀p,
      nABp, d₀, d₁, nRaw, nAp, nBp]
    simp only [Bicategory.twoFactorNaturalityIso, Iso.trans_hom,
      Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom]
    apply Prod.ext
    · simp only [prod_comp, prod_Hom, Iso.prod_hom, Iso.trans_hom,
        Iso.symm_hom, Iso.refl_hom, prod_whiskerRight_fst,
        prod_whiskerLeft_fst, prod_associator_inv_fst,
        prod_associator_hom_fst, Category.assoc]
      simp
    · simp only [prod_comp, prod_Hom, Iso.prod_hom, Iso.trans_hom,
        Iso.symm_hom, Iso.refl_hom, unitors_inv_equal,
        prod_whiskerRight_fst, whiskerRight_id, Category.id_comp,
        prod_whiskerRight_snd,
        Category.assoc, prod_whiskerLeft_fst, prod_associator_inv_fst,
        prod_whiskerLeft_snd, whiskerLeft_comp, whiskerLeft_rightUnitor,
        id_whiskerLeft, Iso.hom_inv_id_assoc, prod_associator_inv_snd,
        prod_associator_hom_fst, prod_associator_hom_snd,
        Iso.inv_hom_id_assoc, whiskerLeft_id, whiskerLeft_rightUnitor_inv,
        Iso.cancel_iso_hom_left, Iso.cancel_iso_inv_left]
      bicategory
  have hMapped := H.mapSquare_hom_congr nABp nRaw d₀ d₁ hRebase
  have key := Pseudofunctor.map_twoFactorNaturalityIso
    (o₀ := (m₀, h)) (o₁ := (m₁, h')) (o₂ := (m₂, h))
    (o₃ := (m₃, h')) (o₄ := (m₄, h)) (o₅ := (m₅, h'))
    (X := Xp) (A' := A₁p) (A := A₀p) (Y := Yp)
    (B' := B₁p) (B₀ := B₀p) (Z := Zp) H nAp nBp
  change
    (H.mapSquare nABp).hom ≫
        ((H.map₂Iso d₀ ≪≫ H.mapComp A₀p B₀p).hom ▷ H.map Zp) =
      (H.map Xp ◁
          (H.map₂Iso d₁ ≪≫ H.mapComp A₁p B₁p).hom) ≫
        (Bicategory.twoFactorNaturalityIso
          (H.mapSquare nAp) (H.mapSquare nBp)).hom
  simp only [Iso.trans_hom, Bicategory.comp_whiskerRight,
    Bicategory.whiskerLeft_comp, Category.assoc]
  rw [← Category.assoc, hMapped]
  simp only [Category.assoc]
  rw [key]

/-- Naturality of right-whisker distribution when the first-slot boundary is
the composite `slideIota (p ≫ q)` square.

This is the composition-specific companion to
`whiskerRightComp_twoFactorNaturality`: that theorem starts with an already
split two-factor naturality square, whereas this theorem compares the unsplit
`slideIota (p ≫ q)` face directly with the pasting of the `p` and `q` faces. -/
theorem whiskerRightComp_squareTensorRight_naturality
    {V : Type uV} [TricategoryData.{xV, wV, vV, uV} V]
    {a b c : V} {m n r : a ⟶ b} (p : m ⟶ n) (q : n ⟶ r)
    {h h' : b ⟶ c} (w : h ⟶ h') :
    (squareTensorRight (Tricategory.TrihomData.slideIota (p ≫ q)) w).hom ≫
        ((whiskerRightComp p q h).hom ▷ (𝟙 r ⊗ₜ w)) =
      ((𝟙 m ⊗ₜ w) ◁ (whiskerRightComp p q h').hom) ≫
        (Bicategory.twoFactorNaturalityIso
          (squareTensorRight (Tricategory.TrihomData.slideIota p) w)
          (squareTensorRight (Tricategory.TrihomData.slideIota q) w)).hom := by
  let H := TricategoryStruct.comp' (a := a) (b := b) (c := c)
  let X : (m, h) ⟶ (m, h') := (𝟙 m, w)
  let A' : (m, h') ⟶ (n, h') := (p, 𝟙 h')
  let A : (m, h) ⟶ (n, h) := (p, 𝟙 h)
  let Y : (n, h) ⟶ (n, h') := (𝟙 n, w)
  let B' : (n, h') ⟶ (r, h') := (q, 𝟙 h')
  let B₀ : (n, h) ⟶ (r, h) := (q, 𝟙 h)
  let Z : (r, h) ⟶ (r, h') := (𝟙 r, w)
  let C' : (m, h') ⟶ (r, h') := (p ≫ q, 𝟙 h')
  let C₀ : (m, h) ⟶ (r, h) := (p ≫ q, 𝟙 h)
  let nP : X ≫ A' ≅ A ≫ Y :=
    Iso.prod (Tricategory.TrihomData.slideIota p) ((ρ_ w) ≪≫ (λ_ w).symm)
  let nQ : Y ≫ B' ≅ B₀ ≫ Z :=
    Iso.prod (Tricategory.TrihomData.slideIota q) ((ρ_ w) ≪≫ (λ_ w).symm)
  let nPQ : X ≫ C' ≅ C₀ ≫ Z :=
    Iso.prod (Tricategory.TrihomData.slideIota (p ≫ q)) ((ρ_ w) ≪≫ (λ_ w).symm)
  let d₀ : C₀ ≅ A ≫ B₀ :=
    Iso.prod (Iso.refl (p ≫ q)) (λ_ (𝟙 h)).symm
  let d₁ : C' ≅ A' ≫ B' :=
    Iso.prod (Iso.refl (p ≫ q)) (λ_ (𝟙 h')).symm
  let nRaw := Bicategory.twoFactorNaturalityIso
      (o₀ := (m, h)) (o₁ := (m, h')) (o₂ := (n, h))
      (o₃ := (n, h')) (o₄ := (r, h)) (o₅ := (r, h'))
      (X := X) (A' := A') (A := A) (Y := Y)
      (B' := B') (B₀ := B₀) (Z := Z) nP nQ
  have hRebase :
      nPQ.hom ≫ (d₀.hom ▷ Z) =
        (X ◁ d₁.hom) ≫ nRaw.hom := by
    dsimp only [X, A', A, Y, B', B₀, Z, C', C₀,
      nPQ, d₀, d₁, nRaw, nP, nQ]
    simp only [Bicategory.twoFactorNaturalityIso, Iso.trans_hom,
      Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom]
    apply Prod.ext
    · dsimp [Tricategory.TrihomData.slideIota]
      simp
    · simp only [prod_comp, prod_Hom, Iso.prod_hom, Iso.trans_hom, Iso.symm_hom,
        Iso.refl_hom, unitors_inv_equal, prod_whiskerRight_fst, whiskerRight_id,
        Category.id_comp, Iso.hom_inv_id, Category.comp_id, prod_whiskerRight_snd,
        Category.assoc, prod_whiskerLeft_fst, prod_associator_inv_fst,
        prod_whiskerLeft_snd, whiskerLeft_comp, whiskerLeft_rightUnitor,
        id_whiskerLeft, Iso.hom_inv_id_assoc, prod_associator_inv_snd,
        prod_associator_hom_fst, prod_associator_hom_snd, Iso.inv_hom_id_assoc,
        whiskerLeft_id, whiskerLeft_rightUnitor_inv, Iso.cancel_iso_hom_left,
        Iso.cancel_iso_inv_left]
      bicategory
  have hMapped := H.mapSquare_hom_congr nPQ nRaw d₀ d₁ hRebase
  set_option backward.isDefEq.respectTransparency false in
    have key := Pseudofunctor.map_twoFactorNaturalityIso
      (o₀ := (m, h)) (o₁ := (m, h')) (o₂ := (n, h))
      (o₃ := (n, h')) (o₄ := (r, h)) (o₅ := (r, h'))
      (X := X) (A' := A') (A := A) (Y := Y)
      (B' := B') (B₀ := B₀) (Z := Z) H nP nQ
  change
    (H.mapSquare nPQ).hom ≫
        ((H.map₂Iso d₀ ≪≫ H.mapComp A B₀).hom ▷ H.map Z) =
      (H.map X ◁ (H.map₂Iso d₁ ≪≫ H.mapComp A' B').hom) ≫
        (Bicategory.twoFactorNaturalityIso
          (H.mapSquare nP) (H.mapSquare nQ)).hom
  simp only [Iso.trans_hom, Bicategory.comp_whiskerRight,
    Bicategory.whiskerLeft_comp, Category.assoc]
  rw [← Category.assoc, hMapped]
  simp only [Category.assoc]
  rw [key]

/-- Naturality of left-whisker distribution over a two-factor pasting. -/
theorem whiskerLeftComp_twoFactorNaturality
    {V : Type uV} [TricategoryData.{xV, wV, vV, uV} V]
    {a b c : V}
    {x x' : a ⟶ b} (w : x ⟶ x')
    {m₀ m₁ m₂ m₃ m₄ m₅ : b ⟶ c}
    {X : m₀ ⟶ m₁} {A₁ : m₁ ⟶ m₃} {A₀ : m₀ ⟶ m₂}
    {Y : m₂ ⟶ m₃} {B₁ : m₃ ⟶ m₅} {B₀ : m₂ ⟶ m₄}
    {Z : m₄ ⟶ m₅}
    (nA : X ≫ A₁ ≅ A₀ ≫ Y) (nB : Y ≫ B₁ ≅ B₀ ≫ Z) :
    (squareTensorLeft w (Bicategory.twoFactorNaturalityIso nA nB)).hom ≫
        ((whiskerLeftComp x A₀ B₀).hom ▷ (w ⊗ₜ Z)) =
      ((w ⊗ₜ X) ◁ (whiskerLeftComp x' A₁ B₁).hom) ≫
        (Bicategory.twoFactorNaturalityIso
          (squareTensorLeft w nA) (squareTensorLeft w nB)).hom := by
  let H := TricategoryStruct.comp' (a := a) (b := b) (c := c)
  let Xp : (x, m₀) ⟶ (x', m₁) := (w, X)
  let A₁p : (x', m₁) ⟶ (x', m₃) := (𝟙 x', A₁)
  let A₀p : (x, m₀) ⟶ (x, m₂) := (𝟙 x, A₀)
  let Yp : (x, m₂) ⟶ (x', m₃) := (w, Y)
  let B₁p : (x', m₃) ⟶ (x', m₅) := (𝟙 x', B₁)
  let B₀p : (x, m₂) ⟶ (x, m₄) := (𝟙 x, B₀)
  let Zp : (x, m₄) ⟶ (x', m₅) := (w, Z)
  let C₁p : (x', m₁) ⟶ (x', m₅) := (𝟙 x', A₁ ≫ B₁)
  let C₀p : (x, m₀) ⟶ (x, m₄) := (𝟙 x, A₀ ≫ B₀)
  let nAp : Xp ≫ A₁p ≅ A₀p ≫ Yp :=
    Iso.prod ((ρ_ w) ≪≫ (λ_ w).symm) nA
  let nBp : Yp ≫ B₁p ≅ B₀p ≫ Zp :=
    Iso.prod ((ρ_ w) ≪≫ (λ_ w).symm) nB
  let nABp : Xp ≫ C₁p ≅ C₀p ≫ Zp :=
    Iso.prod ((ρ_ w) ≪≫ (λ_ w).symm)
      (Bicategory.twoFactorNaturalityIso nA nB)
  let d₀ : C₀p ≅ A₀p ≫ B₀p :=
    Iso.prod (λ_ (𝟙 x)).symm (Iso.refl (A₀ ≫ B₀))
  let d₁ : C₁p ≅ A₁p ≫ B₁p :=
    Iso.prod (λ_ (𝟙 x')).symm (Iso.refl (A₁ ≫ B₁))
  let nRaw := Bicategory.twoFactorNaturalityIso
    (o₀ := (x, m₀)) (o₁ := (x', m₁)) (o₂ := (x, m₂))
    (o₃ := (x', m₃)) (o₄ := (x, m₄)) (o₅ := (x', m₅))
    (X := Xp) (A' := A₁p) (A := A₀p) (Y := Yp)
    (B' := B₁p) (B₀ := B₀p) (Z := Zp) nAp nBp
  have hRebase :
      nABp.hom ≫ (d₀.hom ▷ Zp) =
        (Xp ◁ d₁.hom) ≫ nRaw.hom := by
    dsimp only [Xp, A₁p, A₀p, Yp, B₁p, B₀p, Zp, C₁p, C₀p,
      nABp, d₀, d₁, nRaw, nAp, nBp]
    simp only [Bicategory.twoFactorNaturalityIso, Iso.trans_hom,
      Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom]
    apply Prod.ext
    · simp only [prod_comp, prod_Hom, Iso.prod_hom, Iso.trans_hom,
        Iso.symm_hom, Iso.refl_hom, unitors_inv_equal,
        prod_whiskerRight_fst, whiskerRight_id, Category.id_comp,
        prod_whiskerRight_snd,
        Category.assoc, prod_whiskerLeft_fst, prod_associator_inv_fst,
        prod_whiskerLeft_snd, whiskerLeft_comp, whiskerLeft_rightUnitor,
        id_whiskerLeft, Iso.hom_inv_id_assoc, prod_associator_inv_snd,
        prod_associator_hom_fst, prod_associator_hom_snd,
        Iso.inv_hom_id_assoc, whiskerLeft_id, whiskerLeft_rightUnitor_inv,
        Iso.cancel_iso_hom_left, Iso.cancel_iso_inv_left]
      bicategory
    · simp only [prod_comp, prod_Hom, Iso.prod_hom, Iso.trans_hom,
        Iso.symm_hom, Iso.refl_hom, prod_whiskerRight_snd,
        prod_whiskerLeft_snd, prod_associator_inv_snd,
        prod_associator_hom_snd, Category.assoc]
      simp
  have hMapped := H.mapSquare_hom_congr nABp nRaw d₀ d₁ hRebase
  have key := Pseudofunctor.map_twoFactorNaturalityIso
    (o₀ := (x, m₀)) (o₁ := (x', m₁)) (o₂ := (x, m₂))
    (o₃ := (x', m₃)) (o₄ := (x, m₄)) (o₅ := (x', m₅))
    (X := Xp) (A' := A₁p) (A := A₀p) (Y := Yp)
    (B' := B₁p) (B₀ := B₀p) (Z := Zp) H nAp nBp
  change
    (H.mapSquare nABp).hom ≫
        ((H.map₂Iso d₀ ≪≫ H.mapComp A₀p B₀p).hom ▷ H.map Zp) =
      (H.map Xp ◁
          (H.map₂Iso d₁ ≪≫ H.mapComp A₁p B₁p).hom) ≫
        (Bicategory.twoFactorNaturalityIso
          (H.mapSquare nAp) (H.mapSquare nBp)).hom
  simp only [Iso.trans_hom, Bicategory.comp_whiskerRight,
    Bicategory.whiskerLeft_comp, Category.assoc]
  rw [← Category.assoc, hMapped]
  simp only [Category.assoc]
  rw [key]

end CategoryTheory.TricategoryStruct

namespace CategoryTheory.Tricategory.TrihomData

open Bicategory Pseudofunctor TricategoryStruct TricategoryData
open scoped Pseudofunctor.StrongTrans

universe x₁ w₁ v₁ u₁ x₂ w₂ v₂ u₂

variable {S : Type u₁} [TricategoryData.{x₁, w₁, v₁, u₁} S]
  {T : Type u₂} [TricategoryData.{x₂, w₂, v₂, u₂} T]

/-- Modification naturality of `χ` naturality whiskered on the left. -/
theorem chiNatWhiskerLeft_dressed
    (E : TrihomData S T) {a b c : S} (f : a ⟶ b)
    {g g' : b ⟶ c} {u v : g ⟶ g'} (Γ : u ⟶ v) :
    IsoDressedEq₂
      (E.chiNatWhiskerLeft f u)
      (E.chiNatWhiskerLeft f v)
      (((E.map₁ f ◁◁ₜ E.map₃ Γ) ▷ E.chiApp f g'))
      (E.chiApp f g ◁ E.map₃ (f ◁◁ₜ Γ)) := by
  let A₀ : (a ⟶ b) × (b ⟶ c) := (f, g)
  let A₁ : (a ⟶ b) × (b ⟶ c) := (f, g')
  let rU : A₀ ⟶ A₁ := (𝟙 f, u)
  let rV : A₀ ⟶ A₁ := (𝟙 f, v)
  let ξ : rU ⟶ rV := (𝟙 (𝟙 f), Γ)
  let B₀ : (E.obj a ⟶ E.obj b) × (E.obj b ⟶ E.obj c) :=
    (E.map₁ f, E.map₁ g)
  let B₁ : (E.obj a ⟶ E.obj b) × (E.obj b ⟶ E.obj c) :=
    (E.map₁ f, E.map₁ g')
  let pU : B₀ ⟶ B₁ := (𝟙 (E.map₁ f), E.map₂ u)
  let pV : B₀ ⟶ B₁ := (𝟙 (E.map₁ f), E.map₂ v)
  let qU : B₀ ⟶ B₁ := (E.map₂ (𝟙 f), E.map₂ u)
  let qV : B₀ ⟶ B₁ := (E.map₂ (𝟙 f), E.map₂ v)
  let cUraw : pU ⟶ qU := ((E.mapId₂ f).inv, 𝟙 (E.map₂ u))
  let cVraw : pV ⟶ qV := ((E.mapId₂ f).inv, 𝟙 (E.map₂ v))
  let sRaw : pU ⟶ pV := (𝟙 (𝟙 (E.map₁ f)), E.map₃ Γ)
  let mRaw : qU ⟶ qV := (𝟙 (E.map₂ (𝟙 f)), E.map₃ Γ)
  let cU : comp'.map pU ≅ comp'.map qU :=
    comp'.map₂Iso ((E.mapId₂ f).symm.prod (Iso.refl (E.map₂ u)))
  let cV : comp'.map pV ≅ comp'.map qV :=
    comp'.map₂Iso ((E.mapId₂ f).symm.prod (Iso.refl (E.map₂ v)))
  let χS := chiSrc E.obj E.homPf a b c
  let χT := chiTgt E.obj E.homPf a b c
  let nU := E.chiNat (𝟙 f) u
  let nV := E.chiNat (𝟙 f) v
  have hMid : χS.map₂ ξ = comp'.map₂ mRaw := by
    dsimp only [χS, ξ, rU, rV, A₀, A₁, mRaw, qU, qV, B₀, B₁,
      Tricategory.chiSrc]
    simp only [Pseudofunctor.comp_map₂', Pseudofunctor.prodMap_map₂,
      PrelaxFunctor.map₂_id]
    rfl
  have hTgt : χT.map₂ ξ = E.map₃ (f ◁◁ₜ Γ) := by
    rfl
  have hRaw : cUraw ≫ mRaw = sRaw ≫ cVraw := by
    dsimp only [cUraw, cVraw, sRaw, mRaw]
    apply Prod.ext <;>
      simp only [prod_comp, prod_Hom, Category.comp_id, Category.id_comp]
  have hRawMapped := congrArg (fun z => comp'.map₂ z) hRaw
  simp only [PrelaxFunctor.map₂_comp] at hRawMapped
  have dCorrBase :
      IsoDressedEq₂ cU cV (E.map₁ f ◁◁ₜ E.map₃ Γ) (χS.map₂ ξ) := by
    constructor
    rw [hMid]
    change comp'.map₂ cUraw ≫ comp'.map₂ mRaw =
      comp'.map₂ sRaw ≫ comp'.map₂ cVraw
    exact hRawMapped
  have dChi :
      IsoDressedEq₂ nU nV
        ((χS.map₂ ξ) ▷ E.chiApp f g')
        (E.chiApp f g ◁ E.map₃ (f ◁◁ₜ Γ)) := by
    constructor
    rw [← hTgt]
    dsimp only [nU, nV, χS, χT, rU, rV, A₀, A₁]
    exact ((E.chi a b c).hom.naturality_naturality ξ).symm
  have d :=
    (dCorrBase.whiskerRight (E.chiApp f g')).trans dChi
  simpa only [cU, cV, nU, nV, TrihomData.chiNatWhiskerLeft] using d

end CategoryTheory.Tricategory.TrihomData
