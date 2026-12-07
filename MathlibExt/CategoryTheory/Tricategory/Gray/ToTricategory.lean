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

public import MathlibExt.CategoryTheory.Tricategory.Gray
public import MathlibExt.CategoryTheory.Tricategory.Basic

import Mathlib.CategoryTheory.Bicategory.EqToHom
import MathlibExt.CategoryTheory.Bicategory.Strict.EqToHom
import MathlibExt.CategoryTheory.Transport
import MathlibExt.CategoryTheory.Tricategory.Duality.HEqSplit
import MathlibExt.CategoryTheory.Bicategory.Normalize.Using
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Prod

/-!
# Tricategory structure from a Gray-category

Every component Gray-category carries an explicit tricategory structure with strict outer
category laws; its formulas correspond to the strict-cubical presentation in Gurski, §6.2.
Hom-bicategories, outer identities, and outer composition are reused directly;
the composition pseudofunctor pairs Gray right whiskering with Gray left
whiskering in diagrammatic order, and its comparison 2-cell isomorphism is the
Gray tensorator with matching orientation. Strict outer associativity and units
supply the associator, unitors, and modification cells, while the nine
tensorator laws prove K5 and the two unit equations.

The construction uses only the component interface: strict hom 2-categories,
outer category laws, whiskering operations with their strict 2-functor laws,
and the tensorator with its naturality, unit, additivity, and whiskering
clauses. It does not construct the higher category of Gray-categories,
the Gray tensor, Yoneda, or strictification. It does not formalize a predicate or equivalence
characterizing strict-cubical tricategories or the comparison with Gray enrichment.


-/

@[expose] public section

namespace CategoryTheory

open Bicategory GrayCategoryStruct GrayCategoryOps

attribute [local instance] GrayCategoryStruct.homBicategory
attribute [local instance] GrayCategoryStruct.homStrict

universe x w v u

namespace GrayCategory

variable {B : Type u} [GrayCategory.{x, w, v} B]
variable {a b c : B}

/-- Object map of Gray composition: diagrammatic 1-cell composition. -/
private abbrev triCompObj (p : (a ⟶ b) × (b ⟶ c)) : a ⟶ c :=
  p.1 ≫ p.2

/-- 1-cell map of Gray composition, in tensorator-source order. -/
private abbrev triCompMap {p q : (a ⟶ b) × (b ⟶ c)} (u : p ⟶ q) :
    triCompObj p ⟶ triCompObj q :=
  (u.1 ▷ₖ p.2) ≫ (q.1 ◁ₖ u.2)

/-- 2-cell map of Gray composition, whiskering each factor in turn. -/
private abbrev triCompMap₂ {p q : (a ⟶ b) × (b ⟶ c)} {u v : p ⟶ q}
    (Γ : u ⟶ v) : triCompMap u ⟶ triCompMap v :=
  ((Γ.1 ▷₃ₖ p.2) ▷ (q.1 ◁ₖ u.2)) ≫ ((v.1 ▷ₖ p.2) ◁ (q.1 ◁₃ₖ Γ.2))

/-- The 1-cell map on an identity pair is the identity 2-cell. -/
private theorem triCompMapId_eq (p : (a ⟶ b) × (b ⟶ c)) :
    triCompMap (𝟙 p) = 𝟙 (triCompObj p) := by
  change (𝟙 p.1 ▷ₖ p.2) ≫ (p.1 ◁ₖ 𝟙 p.2) = 𝟙 (p.1 ≫ p.2)
  rw [whiskerR_id₂, whiskerL_id₂, Category.id_comp]

/-- Unit comparison for Gray composition, via the whiskering unit laws. -/
private def triCompMapId (p : (a ⟶ b) × (b ⟶ c)) :
    triCompMap (𝟙 p) ≅ 𝟙 (triCompObj p) :=
  eqToIso (triCompMapId_eq p)

/-- The 1-cell map on a composite pair, unfolded to whiskered factors. -/
private theorem triCompMapComp_eq {p q r : (a ⟶ b) × (b ⟶ c)}
    (u : p ⟶ q) (v : q ⟶ r) :
    triCompMap (u ≫ v) =
      ((u.1 ▷ₖ p.2) ≫ (v.1 ▷ₖ p.2)) ≫ ((r.1 ◁ₖ u.2) ≫ (r.1 ◁ₖ v.2)) := by
  change ((u.1 ≫ v.1) ▷ₖ p.2) ≫ (r.1 ◁ₖ (u.2 ≫ v.2)) =
    ((u.1 ▷ₖ p.2) ≫ (v.1 ▷ₖ p.2)) ≫ ((r.1 ◁ₖ u.2) ≫ (r.1 ◁ₖ v.2))
  rw [whiskerR_comp₂, whiskerL_comp₂]

/-- Comparison for Gray composition: whiskering additivity plus the tensorator. -/
private def triCompMapComp {p q r : (a ⟶ b) × (b ⟶ c)}
    (u : p ⟶ q) (v : q ⟶ r) : triCompMap (u ≫ v) ≅ triCompMap u ≫ triCompMap v :=
  eqToIso (triCompMapComp_eq u v) ≪≫
    (α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _).symm) ≪≫
    whiskerLeftIso _ (whiskerRightIso (GrayCategory.tensorator v.1 u.2) _) ≪≫
    (whiskerLeftIso _ (α_ _ _ _) ≪≫ (α_ _ _ _).symm)

/-- The 2-cell map preserves identity 3-cells. -/
private theorem triCompMap₂_id {p q : (a ⟶ b) × (b ⟶ c)} (u : p ⟶ q) :
    triCompMap₂ (𝟙 u) = 𝟙 (triCompMap u) := by
  simp [triCompMap₂]

/-- The 2-cell map preserves vertical composition of 3-cells. -/
private theorem triCompMap₂_comp {p q : (a ⟶ b) × (b ⟶ c)}
    {u v w : p ⟶ q} (Γ : u ⟶ v) (Δ : v ⟶ w) :
    triCompMap₂ (Γ ≫ Δ) = triCompMap₂ Γ ≫ triCompMap₂ Δ := by
  simp only [triCompMap₂, Bicategory.Prod.uniformProd_vcomp_fst,
    Bicategory.Prod.uniformProd_vcomp_snd, whiskerR₃_comp, whiskerL₃_comp,
    comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [whisker_exchange_assoc]

/-- The hom-wise functorial part of Gray composition, before adding its tensorator
comparison. Structural 3-cells can be normalized with `PrelaxFunctor.map₂_eqToHom`. -/
private def triCompPrelax (a b c : B) :
    PrelaxFunctor ((a ⟶ b) × (b ⟶ c)) (a ⟶ c) where
  obj p := triCompObj p
  map u := triCompMap u
  map₂ Γ := triCompMap₂ Γ
  map₂_id u := triCompMap₂_id u
  map₂_comp Γ Δ := triCompMap₂_comp Γ Δ

private theorem whiskerRight_comp_heq
    {D : Type u} [Bicategory.{w, v} D] [Bicategory.Strict D]
    {a b c d : D} {f f' : a ⟶ b} (η : f ⟶ f')
    (g : b ⟶ c) (h : c ⟶ d) :
    HEq (η ▷ (g ≫ h)) ((η ▷ g) ▷ h) := by
  rw [whiskerRight_comp]
  simp only [Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv]
  exact (eqToHom_comp_heq ..).trans (comp_eqToHom_heq ..)

private theorem comp_whiskerLeft_heq
    {D : Type u} [Bicategory.{w, v} D] [Bicategory.Strict D]
    {a b c d : D} (f : a ⟶ b) (g : b ⟶ c)
    {h h' : c ⟶ d} (η : h ⟶ h') :
    HEq ((f ≫ g) ◁ η) (f ◁ (g ◁ η)) := by
  rw [comp_whiskerLeft]
  simp only [Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv]
  exact (eqToHom_comp_heq ..).trans (comp_eqToHom_heq ..)

private theorem whisker_assoc_heq
    {D : Type u} [Bicategory.{w, v} D] [Bicategory.Strict D]
    {a b c d : D} (f : a ⟶ b) {g g' : b ⟶ c}
    (η : g ⟶ g') (h : c ⟶ d) :
    HEq ((f ◁ η) ▷ h) (f ◁ (η ▷ h)) := by
  rw [whisker_assoc]
  simp only [Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv]
  exact (eqToHom_comp_heq ..).trans (comp_eqToHom_heq ..)

private theorem id_heq_of_eq {D : Type u} [CategoryStruct.{w} D]
    {X Y : D} (h : X = Y) : HEq (𝟙 X) (𝟙 Y) := by
  subst h
  rfl

private theorem id₂_heq_full
    {D : Type u} [Bicategory.{w, v} D]
    {a a' b b' : D} (ha : a = a') (hb : b = b')
    {f : a ⟶ b} {f' : a' ⟶ b'} (hf : HEq f f') : HEq (𝟙 f) (𝟙 f') := by
  subst ha
  subst hb
  cases hf
  rfl

private theorem eqToHom_square_of_heq
    {D : Type u} [Category.{w} D] {W X Y Z : D}
    {f : W ⟶ X} {g : Y ⟶ Z} (p : W = Y) (q : X = Z)
    (h : HEq f g) : f ≫ eqToHom q = eqToHom p ≫ g := by
  apply (comp_eqToHom_iff q f (eqToHom p ≫ g)).2
  simpa only [Category.assoc] using (conj_eqToHom_iff_heq f g p q).2 h

private theorem heq_whiskerRight_full
    {D : Type u} [Bicategory.{w, v} D]
    {a a' b b' c c' : D} (ha : a = a') (hb : b = b') (hc : c = c')
    {f g : a ⟶ b} {f' g' : a' ⟶ b'}
    {h : b ⟶ c} {h' : b' ⟶ c'}
    (hf : HEq f f') (hg : HEq g g') (hh : HEq h h')
    {Γ : f ⟶ g} {Γ' : f' ⟶ g'} (hΓ : HEq Γ Γ') :
    HEq (Γ ▷ h) (Γ' ▷ h') := by
  subst ha
  subst hb
  subst hc
  cases hf
  cases hg
  cases hh
  cases hΓ
  rfl

private theorem heq_whiskerLeft_full
    {D : Type u} [Bicategory.{w, v} D]
    {a a' b b' c c' : D} (ha : a = a') (hb : b = b') (hc : c = c')
    {f : a ⟶ b} {f' : a' ⟶ b'}
    {g h : b ⟶ c} {g' h' : b' ⟶ c'}
    (hf : HEq f f') (hg : HEq g g') (hh : HEq h h')
    {Γ : g ⟶ h} {Γ' : g' ⟶ h'} (hΓ : HEq Γ Γ') :
    HEq (f ◁ Γ) (f' ◁ Γ') := by
  subst ha
  subst hb
  subst hc
  cases hf
  cases hg
  cases hh
  cases hΓ
  rfl

private theorem heq_vcomp₃_full
    {D : Type u} [Bicategory.{w, v} D]
    {a a' b b' : D} (ha : a = a') (hb : b = b')
    {f₀ f₁ f₂ f₃ : a ⟶ b} {g₀ g₁ g₂ g₃ : a' ⟶ b'}
    (h₀ : HEq f₀ g₀) (h₁ : HEq f₁ g₁)
    (h₂ : HEq f₂ g₂) (h₃ : HEq f₃ g₃)
    {Γ₀ : f₀ ⟶ f₁} {Γ₁ : f₁ ⟶ f₂} {Γ₂ : f₂ ⟶ f₃}
    {Δ₀ : g₀ ⟶ g₁} {Δ₁ : g₁ ⟶ g₂} {Δ₂ : g₂ ⟶ g₃}
    (hΓ₀ : HEq Γ₀ Δ₀) (hΓ₁ : HEq Γ₁ Δ₁) (hΓ₂ : HEq Γ₂ Δ₂) :
    HEq ((Γ₀ ≫ Γ₁) ≫ Γ₂) (Δ₀ ≫ (Δ₁ ≫ Δ₂)) := by
  subst ha
  subst hb
  cases h₀
  cases h₁
  cases h₂
  cases h₃
  cases hΓ₀
  cases hΓ₁
  cases hΓ₂
  exact heq_of_eq (Category.assoc _ _ _)

private theorem whiskerR₃_comp₁_heq
    {D : Type u} [GrayCategoryOps.{x, w, v} D]
    {a b c d : D} {f g : a ⟶ b} {η η' : f ⟶ g} (Γ : η ⟶ η')
    (h : b ⟶ c) (k : c ⟶ d) :
    HEq (Γ ▷₃ₖ (h ≫ k)) ((Γ ▷₃ₖ h) ▷₃ₖ k) := by
  rw [GrayCategoryOps.whiskerR₃_comp₁]
  let core := (Γ ▷₃ₖ h) ▷₃ₖ k
  have hRight : HEq (core ▷ eqToHom (Category.assoc g h k)) core :=
    Bicategory.whiskerRight_eqToHom_HEq core _
  have hMiddle : HEq
      (eqToHom (Category.assoc f h k).symm ◁
        (core ▷ eqToHom (Category.assoc g h k))) core :=
    (Bicategory.eqToHom_whiskerLeft_HEq _ _).trans hRight
  exact (eqToHom_comp_heq ..).trans ((comp_eqToHom_heq ..).trans hMiddle)

private theorem whiskerR₃_whiskerRight_heq
    {D : Type u} [GrayCategoryOps.{x, w, v} D]
    {a b c : D} {f g m : a ⟶ b} {η η' : f ⟶ g} (Γ : η ⟶ η')
    (k : g ⟶ m) (h : b ⟶ c) :
    HEq ((Γ ▷ k) ▷₃ₖ h) ((Γ ▷₃ₖ h) ▷ (k ▷ₖ h)) := by
  rw [GrayCategoryOps.whiskerR₃_whiskerRight]
  exact (eqToHom_comp_heq ..).trans (comp_eqToHom_heq ..)

private theorem whiskerR₃_whiskerLeft_heq
    {D : Type u} [GrayCategoryOps.{x, w, v} D]
    {a b c : D} {f g m : a ⟶ b} (η : f ⟶ g) {k l : g ⟶ m}
    (Γ : k ⟶ l) (h : b ⟶ c) :
    HEq ((η ◁ Γ) ▷₃ₖ h) ((η ▷ₖ h) ◁ (Γ ▷₃ₖ h)) := by
  rw [GrayCategoryOps.whiskerR₃_whiskerLeft]
  exact (eqToHom_comp_heq ..).trans (comp_eqToHom_heq ..)

private theorem whiskerL₃_whiskerRight_heq
    {D : Type u} [GrayCategoryOps.{x, w, v} D]
    {a b c : D} (f : a ⟶ b) {g h m : b ⟶ c} {θ θ' : g ⟶ h}
    (Γ : θ ⟶ θ') (k : h ⟶ m) :
    HEq (f ◁₃ₖ (Γ ▷ k)) ((f ◁₃ₖ Γ) ▷ (f ◁ₖ k)) := by
  rw [GrayCategoryOps.whiskerL₃_whiskerRight]
  exact (eqToHom_comp_heq ..).trans (comp_eqToHom_heq ..)

private theorem whiskerL₃_whiskerLeft_heq
    {D : Type u} [GrayCategoryOps.{x, w, v} D]
    {a b c : D} (f : a ⟶ b) {g h m : b ⟶ c} (θ : g ⟶ h)
    {k l : h ⟶ m} (Γ : k ⟶ l) :
    HEq (f ◁₃ₖ (θ ◁ Γ)) ((f ◁ₖ θ) ◁ (f ◁₃ₖ Γ)) := by
  rw [GrayCategoryOps.whiskerL₃_whiskerLeft]
  exact (eqToHom_comp_heq ..).trans (comp_eqToHom_heq ..)

private theorem whiskerL₃_whiskerR₃_heq
    {D : Type u} [GrayCategoryOps.{x, w, v} D]
    {a b c d : D} (f : a ⟶ b) {g h : b ⟶ c} {θ θ' : g ⟶ h}
    (Γ : θ ⟶ θ') (k : c ⟶ d) :
    HEq ((f ◁₃ₖ Γ) ▷₃ₖ k) (f ◁₃ₖ (Γ ▷₃ₖ k)) := by
  rw [GrayCategoryOps.whiskerL₃_whiskerR₃]
  let core := f ◁₃ₖ (Γ ▷₃ₖ k)
  have hRight : HEq (core ▷ eqToHom (Category.assoc f h k).symm) core :=
    Bicategory.whiskerRight_eqToHom_HEq core _
  have hMiddle : HEq
      (eqToHom (Category.assoc f g k) ◁
        (core ▷ eqToHom (Category.assoc f h k).symm)) core :=
    (Bicategory.eqToHom_whiskerLeft_HEq _ _).trans hRight
  exact (eqToHom_comp_heq ..).trans ((comp_eqToHom_heq ..).trans hMiddle)

private theorem comp_whiskerL₃_heq
    {D : Type u} [GrayCategoryOps.{x, w, v} D]
    {a b c d : D} (f : a ⟶ b) (g : b ⟶ c) {h k : c ⟶ d}
    {θ θ' : h ⟶ k} (Γ : θ ⟶ θ') :
    HEq ((f ≫ g) ◁₃ₖ Γ) (f ◁₃ₖ (g ◁₃ₖ Γ)) := by
  rw [GrayCategoryOps.comp_whiskerL₃]
  let core := f ◁₃ₖ (g ◁₃ₖ Γ)
  have hRight : HEq (core ▷ eqToHom (Category.assoc f g k).symm) core :=
    Bicategory.whiskerRight_eqToHom_HEq core _
  have hMiddle : HEq
      (eqToHom (Category.assoc f g h) ◁
        (core ▷ eqToHom (Category.assoc f g k).symm)) core :=
    (Bicategory.eqToHom_whiskerLeft_HEq _ _).trans hRight
  exact (eqToHom_comp_heq ..).trans ((comp_eqToHom_heq ..).trans hMiddle)

private theorem gray_whiskerR_comp_heq
    {D : Type u} [GrayCategoryOps.{x, w, v} D]
    {a b c d : D} {f g : a ⟶ b} (η : f ⟶ g)
    (h : b ⟶ c) (k : c ⟶ d) :
    HEq (η ▷ₖ (h ≫ k)) ((η ▷ₖ h) ▷ₖ k) := by
  rw [GrayCategoryOps.whiskerR_comp]
  exact (eqToHom_comp_heq ..).trans (comp_eqToHom_heq ..)

private theorem gray_whiskerL_whiskerR_heq
    {D : Type u} [GrayCategoryOps.{x, w, v} D]
    {a b c d : D} (f : a ⟶ b) {g h : b ⟶ c} (θ : g ⟶ h)
    (k : c ⟶ d) :
    HEq ((f ◁ₖ θ) ▷ₖ k) (f ◁ₖ (θ ▷ₖ k)) := by
  rw [GrayCategoryOps.whiskerL_whiskerR]
  exact (eqToHom_comp_heq ..).trans (comp_eqToHom_heq ..)

private theorem gray_comp_whiskerL_heq
    {D : Type u} [GrayCategoryOps.{x, w, v} D]
    {a b c d : D} (f : a ⟶ b) (g : b ⟶ c)
    {h k : c ⟶ d} (θ : h ⟶ k) :
    HEq ((f ≫ g) ◁ₖ θ) (f ◁ₖ (g ◁ₖ θ)) := by
  rw [GrayCategoryOps.comp_whiskerL]
  exact (eqToHom_comp_heq ..).trans (comp_eqToHom_heq ..)

private theorem gray_assocTail_heq
    {D : Type u} [GrayCategoryOps.{x, w, v} D]
    {a b c d : D} (f : a ⟶ b) {g h : b ⟶ c} (θ : g ⟶ h)
    {k l : c ⟶ d} (δ : k ⟶ l) :
    HEq (((f ◁ₖ θ) ▷ₖ k) ≫ ((f ≫ h) ◁ₖ δ))
      (f ◁ₖ ((θ ▷ₖ k) ≫ (h ◁ₖ δ))) := by
  have h₁ := gray_whiskerL_whiskerR_heq f θ k
  have h₂ := gray_comp_whiskerL_heq f h δ
  have hComp : HEq (((f ◁ₖ θ) ▷ₖ k) ≫ ((f ≫ h) ◁ₖ δ))
      ((f ◁ₖ (θ ▷ₖ k)) ≫ (f ◁ₖ (h ◁ₖ δ))) :=
    Bicategory.heq_bicat_comp (H := (a ⟶ d))
      (f := (f ◁ₖ θ) ▷ₖ k) (g := (f ≫ h) ◁ₖ δ)
      (f' := f ◁ₖ (θ ▷ₖ k)) (g' := f ◁ₖ (h ◁ₖ δ))
      (Category.assoc f g k) (Category.assoc f h k) (Category.assoc f h l)
      (hf := h₁) (hg := h₂)
  exact hComp.trans
    (heq_of_eq (GrayCategoryOps.whiskerL_comp₂ f (θ ▷ₖ k) (h ◁ₖ δ)).symm)

private theorem gray_assocFirst_heq
    {D : Type u} [GrayCategoryOps.{x, w, v} D]
    {a b c d : D} {p q : a ⟶ b} {η η' : p ⟶ q} (Γ : η ⟶ η')
    {g g' : b ⟶ c} (θ : g ⟶ g') {k k' : c ⟶ d} (δ : k ⟶ k') :
    HEq (((((Γ ▷₃ₖ g) ▷ (q ◁ₖ θ)) ▷₃ₖ k) ▷ ((q ≫ g') ◁ₖ δ)))
      ((Γ ▷₃ₖ (g ≫ k)) ▷
        (q ◁ₖ ((θ ▷ₖ k) ≫ (g' ◁ₖ δ)))) := by
  let coreL := (Γ ▷₃ₖ g) ▷₃ₖ k
  let tail₁ := (q ◁ₖ θ) ▷ₖ k
  let tail₂ := (q ≫ g') ◁ₖ δ
  let tailR := q ◁ₖ ((θ ▷ₖ k) ≫ (g' ◁ₖ δ))
  have hLift := whiskerR₃_whiskerRight_heq (Γ ▷₃ₖ g) (q ◁ₖ θ) k
  have hLiftTail : HEq
      (((((Γ ▷₃ₖ g) ▷ (q ◁ₖ θ)) ▷₃ₖ k) ▷ tail₂))
      (((coreL ▷ tail₁) ▷ tail₂)) :=
    heq_whiskerRight_full (D := (a ⟶ d)) rfl rfl rfl
      (heq_of_eq (GrayCategoryOps.whiskerR_comp₂ (η ▷ₖ g) (q ◁ₖ θ) k))
      (heq_of_eq (GrayCategoryOps.whiskerR_comp₂ (η' ▷ₖ g) (q ◁ₖ θ) k))
      HEq.rfl hLift
  have hLeft : HEq
      (((((Γ ▷₃ₖ g) ▷ (q ◁ₖ θ)) ▷₃ₖ k) ▷ tail₂))
      (coreL ▷ (tail₁ ≫ tail₂)) :=
    hLiftTail.trans (whiskerRight_comp_heq coreL tail₁ tail₂).symm
  have hCore := (whiskerR₃_comp₁_heq Γ g k).symm
  have hTail := gray_assocTail_heq q θ δ
  have hRight : HEq (coreL ▷ (tail₁ ≫ tail₂))
      ((Γ ▷₃ₖ (g ≫ k)) ▷ tailR) :=
    heq_whiskerRight_full (D := (a ⟶ d))
      (Category.assoc p g k) (Category.assoc q g k) (Category.assoc q g' k')
      (gray_whiskerR_comp_heq η g k).symm
      (gray_whiskerR_comp_heq η' g k).symm hTail hCore
  exact hLeft.trans hRight

private theorem gray_assocMiddle_heq
    {D : Type u} [GrayCategoryOps.{x, w, v} D]
    {a b c d : D} {p q : a ⟶ b} (η : p ⟶ q)
    {g g' : b ⟶ c} {θ θ' : g ⟶ g'} (Γ : θ ⟶ θ')
    {k k' : c ⟶ d} (δ : k ⟶ k') :
    HEq (((((η ▷ₖ g) ◁ (q ◁₃ₖ Γ)) ▷₃ₖ k) ▷ ((q ≫ g') ◁ₖ δ)))
      ((η ▷ₖ (g ≫ k)) ◁
        (q ◁₃ₖ ((Γ ▷₃ₖ k) ▷ (g' ◁ₖ δ)))) := by
  let leftL := (η ▷ₖ g) ▷ₖ k
  let leftR := η ▷ₖ (g ≫ k)
  let coreL := (q ◁₃ₖ Γ) ▷₃ₖ k
  let coreR := q ◁₃ₖ (Γ ▷₃ₖ k)
  let tailL := (q ≫ g') ◁ₖ δ
  let tailR := q ◁ₖ (g' ◁ₖ δ)
  have hLift := whiskerR₃_whiskerLeft_heq (η ▷ₖ g) (q ◁₃ₖ Γ) k
  have hLiftTail : HEq
      (((((η ▷ₖ g) ◁ (q ◁₃ₖ Γ)) ▷₃ₖ k) ▷ tailL))
      (((leftL ◁ coreL) ▷ tailL)) :=
    heq_whiskerRight_full (D := (a ⟶ d)) rfl rfl rfl
      (heq_of_eq (GrayCategoryOps.whiskerR_comp₂ (η ▷ₖ g) (q ◁ₖ θ) k))
      (heq_of_eq (GrayCategoryOps.whiskerR_comp₂ (η ▷ₖ g) (q ◁ₖ θ') k))
      HEq.rfl hLift
  have hLeft : HEq
      (((((η ▷ₖ g) ◁ (q ◁₃ₖ Γ)) ▷₃ₖ k) ▷ tailL))
      (leftL ◁ (coreL ▷ tailL)) :=
    hLiftTail.trans (whisker_assoc_heq leftL coreL tailL)
  have hInnerR := whiskerL₃_whiskerRight_heq q (Γ ▷₃ₖ k) (g' ◁ₖ δ)
  have hRight : HEq
      ((leftR ◁ (q ◁₃ₖ ((Γ ▷₃ₖ k) ▷ (g' ◁ₖ δ)))))
      (leftR ◁ (coreR ▷ tailR)) :=
    heq_whiskerLeft_full (D := (a ⟶ d)) rfl rfl rfl HEq.rfl
      (heq_of_eq (GrayCategoryOps.whiskerL_comp₂ q (θ ▷ₖ k) (g' ◁ₖ δ)))
      (heq_of_eq (GrayCategoryOps.whiskerL_comp₂ q (θ' ▷ₖ k) (g' ◁ₖ δ)))
      hInnerR
  have hCore := whiskerL₃_whiskerR₃_heq q Γ k
  have hTail := gray_comp_whiskerL_heq q g' δ
  have hCoreTail : HEq (coreL ▷ tailL) (coreR ▷ tailR) :=
    heq_whiskerRight_full (D := (a ⟶ d))
      (Category.assoc q g k) (Category.assoc q g' k) (Category.assoc q g' k')
      (gray_whiskerL_whiskerR_heq q θ k)
      (gray_whiskerL_whiskerR_heq q θ' k) hTail hCore
  have hSource : HEq (((q ◁ₖ θ) ▷ₖ k) ≫ tailL)
      ((q ◁ₖ (θ ▷ₖ k)) ≫ tailR) :=
    (gray_assocTail_heq q θ δ).trans
      (heq_of_eq (GrayCategoryOps.whiskerL_comp₂ q (θ ▷ₖ k) (g' ◁ₖ δ)))
  have hTarget : HEq (((q ◁ₖ θ') ▷ₖ k) ≫ tailL)
      ((q ◁ₖ (θ' ▷ₖ k)) ≫ tailR) :=
    (gray_assocTail_heq q θ' δ).trans
      (heq_of_eq (GrayCategoryOps.whiskerL_comp₂ q (θ' ▷ₖ k) (g' ◁ₖ δ)))
  have hCompareRaw := heq_whiskerLeft_full (D := (a ⟶ d))
      (f := leftL) (f' := leftR)
      (g := ((q ◁ₖ θ) ▷ₖ k) ≫ tailL)
      (h := ((q ◁ₖ θ') ▷ₖ k) ≫ tailL)
      (g' := (q ◁ₖ (θ ▷ₖ k)) ≫ tailR)
      (h' := (q ◁ₖ (θ' ▷ₖ k)) ≫ tailR)
      (Γ := coreL ▷ tailL) (Γ' := coreR ▷ tailR)
      (Category.assoc p g k) (Category.assoc q g k) (Category.assoc q g' k')
      (gray_whiskerR_comp_heq η g k).symm
      hSource hTarget (hΓ := hCoreTail)
  have hCompare : HEq (leftL ◁ (coreL ▷ tailL))
      (leftR ◁ (coreR ▷ tailR)) := by
    simpa only [leftL, leftR, coreL, coreR, tailL, tailR] using hCompareRaw
  exact hLeft.trans (hCompare.trans hRight.symm)

private theorem gray_assocHead_heq
    {D : Type u} [GrayCategoryOps.{x, w, v} D]
    {a b c d : D} {p q : a ⟶ b} (η : p ⟶ q)
    {g g' : b ⟶ c} (θ : g ⟶ g') (k : c ⟶ d) :
    HEq ((((η ▷ₖ g) ≫ (q ◁ₖ θ)) ▷ₖ k))
      ((η ▷ₖ (g ≫ k)) ≫ (q ◁ₖ (θ ▷ₖ k))) := by
  rw [GrayCategoryOps.whiskerR_comp₂]
  exact Bicategory.heq_bicat_comp (H := (a ⟶ d))
    (f := (η ▷ₖ g) ▷ₖ k) (g := (q ◁ₖ θ) ▷ₖ k)
    (f' := η ▷ₖ (g ≫ k)) (g' := q ◁ₖ (θ ▷ₖ k))
    (Category.assoc p g k) (Category.assoc q g k) (Category.assoc q g' k)
    (hf := (gray_whiskerR_comp_heq η g k).symm)
    (hg := gray_whiskerL_whiskerR_heq q θ k)

private theorem gray_assocLast_heq
    {D : Type u} [GrayCategoryOps.{x, w, v} D]
    {a b c d : D} {p q : a ⟶ b} (η : p ⟶ q)
    {g g' : b ⟶ c} (θ : g ⟶ g')
    {k k' : c ⟶ d} {δ δ' : k ⟶ k'} (Γ : δ ⟶ δ') :
    HEq (((((η ▷ₖ g) ≫ (q ◁ₖ θ)) ▷ₖ k) ◁ ((q ≫ g') ◁₃ₖ Γ)))
      ((η ▷ₖ (g ≫ k)) ◁
        (q ◁₃ₖ ((θ ▷ₖ k) ◁ (g' ◁₃ₖ Γ)))) := by
  let leftL := (((η ▷ₖ g) ≫ (q ◁ₖ θ)) ▷ₖ k)
  let leftR := (η ▷ₖ (g ≫ k)) ≫ (q ◁ₖ (θ ▷ₖ k))
  let coreL := (q ≫ g') ◁₃ₖ Γ
  let coreR := q ◁₃ₖ (g' ◁₃ₖ Γ)
  have hLeft := gray_assocHead_heq η θ k
  have hCore := comp_whiskerL₃_heq q g' Γ
  have hCompare : HEq (leftL ◁ coreL) (leftR ◁ coreR) :=
    heq_whiskerLeft_full (D := (a ⟶ d))
      (f := leftL) (f' := leftR)
      (g := (q ≫ g') ◁ₖ δ) (h := (q ≫ g') ◁ₖ δ')
      (g' := q ◁ₖ (g' ◁ₖ δ)) (h' := q ◁ₖ (g' ◁ₖ δ'))
      (Γ := coreL) (Γ' := coreR)
      (Category.assoc p g k) (Category.assoc q g' k) (Category.assoc q g' k')
      hLeft (gray_comp_whiskerL_heq q g' δ)
      (gray_comp_whiskerL_heq q g' δ') hCore
  have hInner := whiskerL₃_whiskerLeft_heq q (θ ▷ₖ k) (g' ◁₃ₖ Γ)
  have hRight : HEq
      ((η ▷ₖ (g ≫ k)) ◁
        (q ◁₃ₖ ((θ ▷ₖ k) ◁ (g' ◁₃ₖ Γ))))
      ((η ▷ₖ (g ≫ k)) ◁
        ((q ◁ₖ (θ ▷ₖ k)) ◁ coreR)) :=
    heq_whiskerLeft_full (D := (a ⟶ d)) rfl rfl rfl HEq.rfl
      (heq_of_eq (GrayCategoryOps.whiskerL_comp₂ q (θ ▷ₖ k) (g' ◁ₖ δ)))
      (heq_of_eq (GrayCategoryOps.whiskerL_comp₂ q (θ ▷ₖ k) (g' ◁ₖ δ')))
      hInner
  have hAssoc := comp_whiskerLeft_heq
    (η ▷ₖ (g ≫ k)) (q ◁ₖ (θ ▷ₖ k)) coreR
  exact hCompare.trans (hAssoc.trans hRight.symm)

private theorem three_whiskerRight_change
    {D : Type u} [Bicategory.{w, v} D] {a b c : D}
    {F₀ F₁ F₂ F₃ : a ⟶ b}
    (Γ₀ : F₀ ⟶ F₁) (Γ₁ : F₁ ⟶ F₂) (Γ₂ : F₂ ⟶ F₃)
    {Y Y' : b ⟶ c} (hY : Y = Y') :
    (Γ₀ ▷ Y) ≫ (Γ₁ ▷ Y) ≫ (Γ₂ ▷ Y) =
      eqToHom (congrArg (fun Z => F₀ ≫ Z) hY) ≫
        ((Γ₀ ▷ Y') ≫ (Γ₁ ▷ Y') ≫ (Γ₂ ▷ Y')) ≫
      eqToHom (congrArg (fun Z => F₃ ≫ Z) hY).symm := by
  cases hY
  simp

/-- The 2-cell map respects left whiskering in the product domain. -/
private theorem triCompWhiskerLeft {p q r : (a ⟶ b) × (b ⟶ c)}
    (f : p ⟶ q) {g h : q ⟶ r} (η : g ⟶ h) :
    triCompMap₂ (f ◁ η) =
      (triCompMapComp f g).hom ≫ triCompMap f ◁ triCompMap₂ η ≫
        (triCompMapComp f h).inv := by
  change (((f.1 ◁ η.1) ▷₃ₖ p.2) ▷ (r.1 ◁ₖ (f.2 ≫ g.2))) ≫
      (((f.1 ≫ h.1) ▷ₖ p.2) ◁ (r.1 ◁₃ₖ (f.2 ◁ η.2))) =
    (triCompMapComp f g).hom ≫ triCompMap f ◁ triCompMap₂ η ≫ (triCompMapComp f h).inv
  unfold triCompMap₂ triCompMap
  simp only [GrayCategoryOps.whiskerR₃_whiskerLeft,
    GrayCategoryOps.whiskerL₃_whiskerLeft,
    comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  unfold triCompMapComp
  simp only [Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_hom, whiskerRightIso_inv, Iso.symm_hom, Iso.symm_inv,
    comp_whiskerLeft]
  simp only [Iso.inv_hom_id_assoc, Category.assoc]
  simp only [← whiskerLeft_comp]
  have h_mid : (f.1 ▷ₖ p.2) ◁ (GrayCategory.tensorator g.1 f.2).hom ▷
      (r.1 ◁ₖ g.2) ≫ (f.1 ▷ₖ p.2) ◁
      (α_ (q.1 ◁ₖ f.2) (g.1 ▷ₖ q.2) (r.1 ◁ₖ g.2)).hom ≫
      (f.1 ▷ₖ p.2) ◁ (q.1 ◁ₖ f.2) ◁ η.1 ▷₃ₖ q.2 ▷ (r.1 ◁ₖ g.2) =
      (f.1 ▷ₖ p.2) ◁ ((GrayCategory.tensorator g.1 f.2).hom ▷ (r.1 ◁ₖ g.2) ≫
        (α_ (q.1 ◁ₖ f.2) (g.1 ▷ₖ q.2) (r.1 ◁ₖ g.2)).hom ≫
        (q.1 ◁ₖ f.2) ◁ η.1 ▷₃ₖ q.2 ▷ (r.1 ◁ₖ g.2)) := by
    simp only [← whiskerLeft_comp]
  rw [← Category.assoc
    ((f.1 ▷ₖ p.2) ◁ (α_ (q.1 ◁ₖ f.2) (g.1 ▷ₖ q.2) (r.1 ◁ₖ g.2)).hom)
    ((f.1 ▷ₖ p.2) ◁ (q.1 ◁ₖ f.2) ◁ η.1 ▷₃ₖ q.2 ▷ (r.1 ◁ₖ g.2))]
  rw [← Category.assoc
    ((f.1 ▷ₖ p.2) ◁ (GrayCategory.tensorator g.1 f.2).hom ▷ (r.1 ◁ₖ g.2))
    ((f.1 ▷ₖ p.2) ◁ (α_ (q.1 ◁ₖ f.2) (g.1 ▷ₖ q.2) (r.1 ◁ₖ g.2)).hom ≫
      (f.1 ▷ₖ p.2) ◁ (q.1 ◁ₖ f.2) ◁ η.1 ▷₃ₖ q.2 ▷ (r.1 ◁ₖ g.2))]
  rw [h_mid]
  have hα : (α_ (q.1 ◁ₖ f.2) (g.1 ▷ₖ q.2) (r.1 ◁ₖ g.2)).hom ≫
      (q.1 ◁ₖ f.2) ◁ ((η.1 ▷₃ₖ q.2) ▷ (r.1 ◁ₖ g.2)) =
      (((q.1 ◁ₖ f.2) ◁ (η.1 ▷₃ₖ q.2)) ▷ (r.1 ◁ₖ g.2)) ≫
        (α_ (q.1 ◁ₖ f.2) (h.1 ▷ₖ q.2) (r.1 ◁ₖ g.2)).hom := by
    simp only [Bicategory.whisker_assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  rw [hα]
  rw [← Category.assoc
    ((GrayCategory.tensorator g.1 f.2).hom ▷ (r.1 ◁ₖ g.2))
    ((((q.1 ◁ₖ f.2) ◁ (η.1 ▷₃ₖ q.2)) ▷ (r.1 ◁ₖ g.2)))]
  rw [← comp_whiskerRight (GrayCategory.tensorator g.1 f.2).hom
    ((q.1 ◁ₖ f.2) ◁ (η.1 ▷₃ₖ q.2))]
  rw [← GrayCategory.tensorator_naturality_left η.1 f.2]
  have h_factor :
      eqToHom (GrayCategoryOps.whiskerR_comp₂ f.1 g.1 p.2) ▷
          (r.1 ◁ₖ (f.2 ≫ g.2)) ≫
        (((f.1 ▷ₖ p.2) ◁ (η.1 ▷₃ₖ p.2)) ▷
          (r.1 ◁ₖ (f.2 ≫ g.2))) ≫
        eqToHom (GrayCategoryOps.whiskerR_comp₂ f.1 h.1 p.2).symm ▷
          (r.1 ◁ₖ (f.2 ≫ g.2)) =
      eqToHom (congrArg (fun Y => ((f.1 ≫ g.1) ▷ₖ p.2) ≫ Y)
          (GrayCategoryOps.whiskerL_comp₂ r.1 f.2 g.2)) ≫
        (eqToHom (GrayCategoryOps.whiskerR_comp₂ f.1 g.1 p.2) ▷
            ((r.1 ◁ₖ f.2) ≫ (r.1 ◁ₖ g.2)) ≫
          (((f.1 ▷ₖ p.2) ◁ (η.1 ▷₃ₖ p.2)) ▷
            ((r.1 ◁ₖ f.2) ≫ (r.1 ◁ₖ g.2))) ≫
          eqToHom (GrayCategoryOps.whiskerR_comp₂ f.1 h.1 p.2).symm ▷
            ((r.1 ◁ₖ f.2) ≫ (r.1 ◁ₖ g.2))) ≫
        eqToHom (congrArg (fun Y => ((f.1 ≫ h.1) ▷ₖ p.2) ≫ Y)
          (GrayCategoryOps.whiskerL_comp₂ r.1 f.2 g.2)).symm := by
    have hY : (r.1 ◁ₖ (f.2 ≫ g.2)) =
        ((r.1 ◁ₖ f.2) ≫ (r.1 ◁ₖ g.2)) :=
      GrayCategoryOps.whiskerL_comp₂ _ _ _
    exact three_whiskerRight_change
      (eqToHom (GrayCategoryOps.whiskerR_comp₂ f.1 g.1 p.2))
      ((f.1 ▷ₖ p.2) ◁ (η.1 ▷₃ₖ p.2))
      (eqToHom (GrayCategoryOps.whiskerR_comp₂ f.1 h.1 p.2).symm) hY
  let tail := ((f.1 ≫ h.1) ▷ₖ p.2) ◁
    (eqToHom (GrayCategoryOps.whiskerL_comp₂ r.1 f.2 g.2) ≫
      ((r.1 ◁ₖ f.2) ◁ (r.1 ◁₃ₖ η.2)) ≫
      eqToHom (GrayCategoryOps.whiskerL_comp₂ r.1 f.2 h.2).symm)
  have h_factor_tail := congrArg (fun k => k ≫ tail) h_factor
  simp only [Category.assoc] at h_factor_tail
  rw [h_factor_tail]
  dsimp [tail]
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  have hExchange := Bicategory.whisker_exchange
    (GrayCategory.tensorator h.1 f.2).hom (r.1 ◁₃ₖ η.2)
  have hExchangeL := congrArg (fun Γ => (f.1 ▷ₖ p.2) ◁ Γ) hExchange
  bicat_rewrite using hExchangeL.symm
  simp only [whiskerLeft_comp, Category.assoc]
  have hCancel :
      ((f.1 ▷ₖ p.2) ◁ ((GrayCategory.tensorator h.1 f.2).hom ▷ (r.1 ◁ₖ h.2))) ≫
        ((f.1 ▷ₖ p.2) ◁ ((GrayCategory.tensorator h.1 f.2).inv ▷ (r.1 ◁ₖ h.2))) =
      𝟙 _ := by
    rw [← whiskerLeft_comp, ← comp_whiskerRight, Iso.hom_inv_id]
    simp only [whiskerLeft_id, id_whiskerRight]
  bicat_rewrite using hCancel
  simp only [Category.id_comp]
  simp only [Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    Bicategory.eqToHom_whiskerRight, Bicategory.whiskerLeft_eqToHom,
    eqToHom_trans]
  have hA :
      HEq (((f.1 ▷ₖ p.2) ◁ (η.1 ▷₃ₖ p.2)) ▷
          ((r.1 ◁ₖ f.2) ≫ (r.1 ◁ₖ g.2)))
        ((f.1 ▷ₖ p.2) ◁
          (((η.1 ▷₃ₖ p.2) ▷ (r.1 ◁ₖ f.2)) ▷ (r.1 ◁ₖ g.2))) := by
    exact (whisker_assoc_heq _ _ _).trans
      (Bicategory.heq_whiskerLeft rfl
        (Bicategory.Strict.assoc (g.1 ▷ₖ p.2) (r.1 ◁ₖ f.2) (r.1 ◁ₖ g.2)).symm
        (Bicategory.Strict.assoc (h.1 ▷ₖ p.2) (r.1 ◁ₖ f.2) (r.1 ◁ₖ g.2)).symm
        (whiskerRight_comp_heq (η.1 ▷₃ₖ p.2) (r.1 ◁ₖ f.2) (r.1 ◁ₖ g.2)))
  have hB :
      HEq (((f.1 ≫ h.1) ▷ₖ p.2) ◁ ((r.1 ◁ₖ f.2) ◁ (r.1 ◁₃ₖ η.2)))
        ((f.1 ▷ₖ p.2) ◁
          (((h.1 ▷ₖ p.2) ≫ (r.1 ◁ₖ f.2)) ◁ (r.1 ◁₃ₖ η.2))) := by
    exact (Bicategory.heq_whiskerLeft
      (GrayCategoryOps.whiskerR_comp₂ f.1 h.1 p.2) rfl rfl HEq.rfl).trans
      ((comp_whiskerLeft_heq _ _ _).trans
        (Bicategory.heq_whiskerLeft rfl
          (Bicategory.Strict.assoc (h.1 ▷ₖ p.2) (r.1 ◁ₖ f.2) (r.1 ◁ₖ g.2))
          (Bicategory.Strict.assoc (h.1 ▷ₖ p.2) (r.1 ◁ₖ f.2) (r.1 ◁ₖ h.2))
          (comp_whiskerLeft_heq _ _ _)).symm)
  apply eq_of_heq
  simp only [eqToHom_trans_assoc]
  let Rf := f.1 ▷ₖ p.2
  let Rg := g.1 ▷ₖ p.2
  let Rh := h.1 ▷ₖ p.2
  let Lf := r.1 ◁ₖ f.2
  let Lg := r.1 ◁ₖ g.2
  let Lh := r.1 ◁ₖ h.2
  let Rfh := (f.1 ≫ h.1) ▷ₖ p.2
  have h₁ : (Rf ≫ Rg) ≫ (Lf ≫ Lg) = Rf ≫ ((Rg ≫ Lf) ≫ Lg) := by
    simp only [Bicategory.Strict.assoc]
  have h₂ : (Rf ≫ Rh) ≫ (Lf ≫ Lg) = Rf ≫ ((Rh ≫ Lf) ≫ Lg) := by
    simp only [Bicategory.Strict.assoc]
  have eR : Rfh = Rf ≫ Rh := GrayCategoryOps.whiskerR_comp₂ f.1 h.1 p.2
  have h₃ : Rfh ≫ (Lf ≫ Lg) = Rf ≫ ((Rh ≫ Lf) ≫ Lg) := by
    rw [eR]
    exact h₂
  have h₄ : Rfh ≫ (Lf ≫ Lh) = Rf ≫ ((Rh ≫ Lf) ≫ Lh) := by
    rw [eR]
    simp only [Bicategory.Strict.assoc]
  have hc₀ : triCompMap (f ≫ g) = (Rf ≫ Rg) ≫ (Lf ≫ Lg) := triCompMapComp_eq f g
  have hc₁ : (Rf ≫ Rh) ≫ (Lf ≫ Lg) = Rfh ≫ (Lf ≫ Lg) :=
    congrArg (fun V => V ≫ (Lf ≫ Lg)) eR.symm
  have hc₂ : Rfh ≫ (Lf ≫ Lh) = triCompMap (f ≫ h) := by
    change Rfh ≫ ((r.1 ◁ₖ f.2) ≫ (r.1 ◁ₖ h.2)) =
      Rfh ≫ (r.1 ◁ₖ (f.2 ≫ h.2))
    exact congrArg (fun V => Rfh ≫ V)
      (GrayCategoryOps.whiskerL_comp₂ r.1 f.2 h.2).symm
  have hC₀ : HEq (eqToHom hc₀) (eqToHom (hc₀.trans h₁)) :=
    (eqToHom_heq_id_dom _ _ hc₀).trans (eqToHom_heq_id_dom _ _ (hc₀.trans h₁)).symm
  have hC₁ : HEq (eqToHom hc₁) (𝟙 (Rf ≫ ((Rh ≫ Lf) ≫ Lg))) :=
    (eqToHom_heq_id_dom _ _ hc₁).trans
      ((eqToHom_heq_id_dom _ _ h₂).symm.trans (eqToHom_heq_id_cod _ _ h₂))
  have hC₂ : HEq (eqToHom hc₂) (eqToHom (h₄.symm.trans hc₂)) :=
    (eqToHom_heq_id_cod _ _ hc₂).trans
      (eqToHom_heq_id_cod _ _ (h₄.symm.trans hc₂)).symm
  have hPast := CategoryTheory.fullPasting₂_heq rfl h₁ h₂ h₃ h₄ rfl
    (c₀ := eqToHom hc₀)
    (u₁ := (Rf ◁ (η.1 ▷₃ₖ p.2)) ▷ (Lf ≫ Lg))
    (c₁ := eqToHom hc₁)
    (u₂ := Rfh ◁ (Lf ◁ (r.1 ◁₃ₖ η.2)))
    (c₂ := eqToHom hc₂)
    (d₀ := eqToHom (hc₀.trans h₁))
    (v₁ := Rf ◁ (((η.1 ▷₃ₖ p.2) ▷ Lf) ▷ Lg))
    (d₁ := 𝟙 (Rf ≫ ((Rh ≫ Lf) ≫ Lg)))
    (v₂ := Rf ◁ ((Rh ≫ Lf) ◁ (r.1 ◁₃ₖ η.2)))
    (d₂ := eqToHom (h₄.symm.trans hc₂))
    hC₀ hA hC₁ hB hC₂
  simpa only [Category.id_comp] using hPast

/-- The 2-cell map respects right whiskering in the product domain. -/
private theorem triCompWhiskerRight {p q r : (a ⟶ b) × (b ⟶ c)}
    {f g : p ⟶ q} (η : f ⟶ g) (h : q ⟶ r) :
    triCompMap₂ (η ▷ h) =
      (triCompMapComp f h).hom ≫ triCompMap₂ η ▷ triCompMap h ≫
        (triCompMapComp g h).inv := by
  change ((η.1 ▷ h.1) ▷₃ₖ p.2) ▷ (r.1 ◁ₖ (f.2 ≫ h.2)) ≫
      (((g.1 ≫ h.1) ▷ₖ p.2) ◁ (r.1 ◁₃ₖ (η.2 ▷ h.2))) =
    (triCompMapComp f h).hom ≫ triCompMap₂ η ▷ triCompMap h ≫
      (triCompMapComp g h).inv
  unfold triCompMap₂ triCompMap
  simp only [GrayCategoryOps.whiskerR₃_whiskerRight,
    GrayCategoryOps.whiskerL₃_whiskerRight,
    comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  unfold triCompMapComp
  simp only [Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_hom, whiskerRightIso_inv, Iso.symm_hom, Iso.symm_inv]
  simp only [Category.assoc]
  simp only [← whiskerLeft_comp]
  have hFactor := three_whiskerRight_change
    (eqToHom (GrayCategoryOps.whiskerR_comp₂ f.1 h.1 p.2))
    ((η.1 ▷₃ₖ p.2) ▷ (h.1 ▷ₖ p.2))
    (eqToHom (GrayCategoryOps.whiskerR_comp₂ g.1 h.1 p.2).symm)
    (GrayCategoryOps.whiskerL_comp₂ r.1 f.2 h.2)
  let tail := ((g.1 ≫ h.1) ▷ₖ p.2) ◁
    (eqToHom (GrayCategoryOps.whiskerL_comp₂ r.1 f.2 h.2) ≫
      ((r.1 ◁₃ₖ η.2) ▷ (r.1 ◁ₖ h.2)) ≫
      eqToHom (GrayCategoryOps.whiskerL_comp₂ r.1 g.2 h.2).symm)
  have hFactorTail := congrArg (fun Γ => Γ ≫ tail) hFactor
  simp only [Category.assoc] at hFactorTail
  rw [hFactorTail]
  dsimp [tail]
  simp only [whiskerLeft_comp]
  have hExchange := Bicategory.whisker_exchange (η.1 ▷₃ₖ p.2)
    (GrayCategory.tensorator h.1 f.2).hom
  have hExchangeR := congrArg (fun Γ => Γ ▷ (r.1 ◁ₖ h.2)) hExchange
  bicat_rewrite using hExchangeR
  have hTensor := GrayCategory.tensorator_naturality_right h.1 η.2
  have hTensorLift := congrArg (fun Γ => (g.1 ▷ₖ p.2) ◁ Γ ▷ (r.1 ◁ₖ h.2)) hTensor
  bicat_rewrite using hTensorLift.symm
  have hCancel :
      ((g.1 ▷ₖ p.2) ◁ (GrayCategory.tensorator h.1 g.2).hom ▷ (r.1 ◁ₖ h.2)) ≫
        ((g.1 ▷ₖ p.2) ◁ (GrayCategory.tensorator h.1 g.2).inv ▷ (r.1 ◁ₖ h.2)) =
      𝟙 _ := by
    rw [← whiskerLeft_comp, ← comp_whiskerRight, Iso.hom_inv_id]
    simp only [whiskerLeft_id, id_whiskerRight]
  bicat_rewrite using hCancel
  simp only [Bicategory.eqToHom_whiskerRight, Bicategory.whiskerLeft_eqToHom,
    eqToHom_trans_assoc]
  simp only [bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom, Iso.symm_hom,
    Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Bicategory.Strict.associator_eqToIso,
    Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso, eqToIso.hom,
    eqToIso.inv, Bicategory.whiskerLeft_eqToHom, id_whiskerLeft, whiskerRight_id,
    id_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id, eqToHom_trans_assoc,
    eqToHom_trans]
  let Rf := f.1 ▷ₖ p.2
  let Rg := g.1 ▷ₖ p.2
  let Rh := h.1 ▷ₖ p.2
  let Lf := r.1 ◁ₖ f.2
  let Lg := r.1 ◁ₖ g.2
  let Lh := r.1 ◁ₖ h.2
  let Rgh := (g.1 ≫ h.1) ▷ₖ p.2
  have h₁ : (Rf ≫ Rh) ≫ (Lf ≫ Lh) = Rf ≫ (Rh ≫ (Lf ≫ Lh)) :=
    Bicategory.Strict.assoc Rf Rh (Lf ≫ Lh)
  have h₂ : (Rg ≫ Rh) ≫ (Lf ≫ Lh) = Rg ≫ (Rh ≫ (Lf ≫ Lh)) :=
    Bicategory.Strict.assoc Rg Rh (Lf ≫ Lh)
  have eR : Rgh = Rg ≫ Rh := GrayCategoryOps.whiskerR_comp₂ g.1 h.1 p.2
  have h₃ : Rgh ≫ (Lf ≫ Lh) = (Rg ≫ Rh) ≫ (Lf ≫ Lh) :=
    congrArg (fun V => V ≫ (Lf ≫ Lh)) eR
  have h₄ : Rgh ≫ (Lg ≫ Lh) = (Rg ≫ Rh) ≫ (Lg ≫ Lh) :=
    congrArg (fun V => V ≫ (Lg ≫ Lh)) eR
  have hc₀ : triCompMap (f ≫ h) = (Rf ≫ Rh) ≫ (Lf ≫ Lh) :=
    triCompMapComp_eq f h
  have hc₁ : (Rg ≫ Rh) ≫ (Lf ≫ Lh) = Rgh ≫ (Lf ≫ Lh) := h₃.symm
  have hc₂ : Rgh ≫ (Lg ≫ Lh) = triCompMap (g ≫ h) := by
    change Rgh ≫ ((r.1 ◁ₖ g.2) ≫ (r.1 ◁ₖ h.2)) =
      Rgh ≫ (r.1 ◁ₖ (g.2 ≫ h.2))
    exact congrArg (fun V => Rgh ≫ V)
      (GrayCategoryOps.whiskerL_comp₂ r.1 g.2 h.2).symm
  have hA : HEq (((η.1 ▷₃ₖ p.2) ▷ Rh) ▷ (Lf ≫ Lh))
      ((η.1 ▷₃ₖ p.2) ▷ (Rh ≫ (Lf ≫ Lh))) :=
    (whiskerRight_comp_heq _ _ _).symm
  have hB : HEq (Rgh ◁ ((r.1 ◁₃ₖ η.2) ▷ Lh))
      ((Rg ≫ Rh) ◁ ((r.1 ◁₃ₖ η.2) ▷ Lh)) :=
    Bicategory.heq_whiskerLeft eR rfl rfl HEq.rfl
  have hC₀ : HEq (eqToHom hc₀) (eqToHom (hc₀.trans h₁)) :=
    (eqToHom_heq_id_dom _ _ hc₀).trans
      (eqToHom_heq_id_dom _ _ (hc₀.trans h₁)).symm
  have hC₁ : HEq (eqToHom hc₁) (eqToHom h₂.symm) :=
    (eqToHom_heq_id_dom _ _ hc₁).trans
      (eqToHom_heq_id_cod _ _ h₂.symm).symm
  have hC₂ : HEq (eqToHom hc₂) (eqToHom (h₄.symm.trans hc₂)) :=
    (eqToHom_heq_id_cod _ _ hc₂).trans
      (eqToHom_heq_id_cod _ _ (h₄.symm.trans hc₂)).symm
  have hPast := CategoryTheory.fullPasting₂_heq rfl h₁ h₂ h₃ h₄ rfl
    (c₀ := eqToHom hc₀)
    (u₁ := ((η.1 ▷₃ₖ p.2) ▷ Rh) ▷ (Lf ≫ Lh))
    (c₁ := eqToHom hc₁)
    (u₂ := Rgh ◁ ((r.1 ◁₃ₖ η.2) ▷ Lh))
    (c₂ := eqToHom hc₂)
    (d₀ := eqToHom (hc₀.trans h₁))
    (v₁ := (η.1 ▷₃ₖ p.2) ▷ (Rh ≫ (Lf ≫ Lh)))
    (d₁ := eqToHom h₂.symm)
    (v₂ := (Rg ≫ Rh) ◁ ((r.1 ◁₃ₖ η.2) ▷ Lh))
    (d₂ := eqToHom (h₄.symm.trans hc₂))
    hC₀ hA hC₁ hB hC₂
  exact eq_of_heq hPast

/-- The 2-cell map respects associators, via tensorator additivity. -/
private theorem triCompAssociator {p q r s : (a ⟶ b) × (b ⟶ c)}
    (f : p ⟶ q) (g : q ⟶ r) (h : r ⟶ s) :
    triCompMap₂ (α_ f g h).hom =
      (triCompMapComp (f ≫ g) h).hom ≫ (triCompMapComp f g).hom ▷ triCompMap h ≫
        (α_ (triCompMap f) (triCompMap g) (triCompMap h)).hom ≫
        triCompMap f ◁ (triCompMapComp g h).inv ≫ (triCompMapComp f (g ≫ h)).inv := by
  let E : triCompMap (f ≫ (g ≫ h)) ≅
      triCompMap f ≫ (triCompMap g ≫ triCompMap h) :=
    triCompMapComp f (g ≫ h) ≪≫
      whiskerLeftIso (triCompMap f) (triCompMapComp g h)
  let L : triCompMap ((f ≫ g) ≫ h) ⟶
      triCompMap f ≫ (triCompMap g ≫ triCompMap h) :=
    (triCompMapComp (f ≫ g) h).hom ≫
      (triCompMapComp f g).hom ▷ triCompMap h ≫
      (α_ (triCompMap f) (triCompMap g) (triCompMap h)).hom
  suffices H : triCompMap₂ (α_ f g h).hom = L ≫ E.inv by
    simpa only [E, L, Iso.trans_inv, whiskerLeftIso_inv, Category.assoc] using H
  apply (Iso.eq_comp_inv E).2
  change (triCompPrelax a b c).map₂ (α_ f g h).hom ≫ E.hom = L
  simp only [Bicategory.Strict.associator_eqToIso, eqToIso.hom,
    PrelaxFunctor.map₂_eqToHom]
  dsimp [E, L]
  simp only [triCompMapComp, triCompMap,
    Bicategory.Prod.uniformProd_comp_fst,
    Bicategory.Prod.uniformProd_comp_snd,
    Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom,
    comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  have hRight := GrayCategory.tensorator_comp_right h.1 f.2 g.2
  have hLeft := GrayCategory.tensorator_comp_left g.1 h.1 f.2
  bicat_rewrite using hRight
  bicat_rewrite using hLeft
  simp only [bicategoricalComp, BicategoricalCoherence.iso,
    Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerRightIso_hom,
    Bicategory.Strict.associator_eqToIso,
    eqToIso.hom, eqToIso.inv, comp_whiskerRight, whiskerLeft_comp,
    Bicategory.eqToHom_whiskerRight, Bicategory.whiskerLeft_eqToHom,
    id_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id,
    eqToHom_trans_assoc, eqToHom_trans]
  simp only [Bicategory.congr_whiskerLeft
      (GrayCategoryOps.whiskerR_comp₂ f.1 g.1 p.2),
    Bicategory.whiskerRight_congr (GrayCategoryOps.whiskerL_comp₂ s.1 g.2 h.2),
    comp_whiskerLeft, whiskerRight_comp, whisker_assoc]
  simp only [Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    comp_whiskerRight, whiskerLeft_comp, Bicategory.eqToHom_whiskerRight,
    Bicategory.whiskerLeft_eqToHom, Category.assoc, eqToHom_trans_assoc,
    eqToHom_trans]
  let A := f.1 ▷ₖ p.2
  let B₁ := g.1 ▷ₖ p.2
  let C₁ := h.1 ▷ₖ p.2
  let D₁ := s.1 ◁ₖ f.2
  let D₂ := r.1 ◁ₖ f.2
  let C₂ := h.1 ▷ₖ q.2
  let E₁ := s.1 ◁ₖ g.2
  let E₂ := r.1 ◁ₖ g.2
  let C₃ := h.1 ▷ₖ r.2
  let F := s.1 ◁ₖ h.2
  let Q := q.1 ◁ₖ f.2
  let G := g.1 ▷ₖ q.2
  let start : (p.1 ≫ p.2) ⟶ (s.1 ≫ s.2) := (triCompPrelax a b c).map
    (Prod.mkHom ((f.1 ≫ g.1) ≫ h.1) ((f.2 ≫ g.2) ≫ h.2))
  have eStart : start = triCompMap ((f ≫ g) ≫ h) := by
    rfl
  have eAssoc : start = triCompMap (f ≫ (g ≫ h)) :=
    eStart.trans (congrArg (fun k => triCompMap k) (Bicategory.Strict.assoc f g h))
  have eL₀ : triCompMap (f ≫ (g ≫ h)) =
      A ≫ ((B₁ ≫ ((C₁ ≫ D₁) ≫ E₁)) ≫ F) := by
    simp only [triCompMap, Bicategory.Prod.uniformProd_comp_fst,
      Bicategory.Prod.uniformProd_comp_snd, whiskerR_comp₂, whiskerL_comp₂,
      A, B₁, C₁, D₁, E₁, F, Bicategory.Strict.assoc]
  have eR₀ : start =
      A ≫ (B₁ ≫ (((C₁ ≫ D₁) ≫ E₁) ≫ F)) := by
    rw [eStart]
    simp only [triCompMap, Bicategory.Prod.uniformProd_comp_fst,
      Bicategory.Prod.uniformProd_comp_snd, whiskerR_comp₂, whiskerL_comp₂,
      A, B₁, C₁, D₁, E₁, F, Bicategory.Strict.assoc]
  have eL₁ : A ≫ ((B₁ ≫ ((D₂ ≫ C₂) ≫ E₁)) ≫ F) =
      A ≫ (((((B₁ ≫ D₂) ≫ C₂) ≫ E₁) ≫ F)) := by
    simp only [Bicategory.Strict.assoc]
  have eR₁ : A ≫ (B₁ ≫ (((D₂ ≫ C₂) ≫ E₁) ≫ F)) =
      A ≫ (B₁ ≫ (D₂ ≫ ((C₂ ≫ E₁) ≫ F))) := by
    simp only [Bicategory.Strict.assoc]
  have eL₂ : A ≫ (Q ≫ (G ≫ ((E₂ ≫ C₃) ≫ F))) =
      triCompMap f ≫ (triCompMap g ≫ triCompMap h) := by
    simp only [triCompMap, A, Q, G, E₂, C₃, F,
      Bicategory.Strict.assoc]
  have eR₂ : (A ≫ ((((Q ≫ G) ≫ E₂) ≫ C₃))) ≫ F =
      triCompMap f ≫ (triCompMap g ≫ triCompMap h) := by
    simp only [triCompMap, A, Q, G, E₂, C₃, F,
      Bicategory.Strict.assoc]
  let sigmaHF := (GrayCategory.tensorator h.1 f.2).hom
  let sigmaGF := (GrayCategory.tensorator g.1 f.2).hom
  let sigmaHG := (GrayCategory.tensorator h.1 g.2).hom
  let commonL := A ◁ ((B₁ ◁ (sigmaHF ▷ E₁)) ▷ F)
  let commonR := A ◁ (B₁ ◁ ((sigmaHF ▷ E₁) ▷ F))
  have hCommonInner : HEq ((B₁ ◁ (sigmaHF ▷ E₁)) ▷ F)
      (B₁ ◁ ((sigmaHF ▷ E₁) ▷ F)) :=
    whisker_assoc_heq B₁ (sigmaHF ▷ E₁) F
  have hCommonSrc : (B₁ ≫ ((C₁ ≫ D₁) ≫ E₁)) ≫ F =
      B₁ ≫ (((C₁ ≫ D₁) ≫ E₁) ≫ F) :=
    Bicategory.Strict.assoc B₁ ((C₁ ≫ D₁) ≫ E₁) F
  have hCommonTgt : (B₁ ≫ ((D₂ ≫ C₂) ≫ E₁)) ≫ F =
      B₁ ≫ (((D₂ ≫ C₂) ≫ E₁) ≫ F) :=
    Bicategory.Strict.assoc B₁ ((D₂ ≫ C₂) ≫ E₁) F
  have hCommon : HEq commonL commonR :=
    Bicategory.heq_whiskerLeft rfl hCommonSrc hCommonTgt hCommonInner
  let left₁ := A ◁ ((((sigmaGF ▷ C₂) ▷ E₁) ▷ F))
  let left₁' := A ◁ ((sigmaGF ▷ (C₂ ≫ E₁)) ▷ F)
  let left₂ := A ◁ (Q ◁ (G ◁ (sigmaHG ▷ F)))
  let left₂' := A ◁ ((((Q ≫ G) ◁ sigmaHG) ▷ F))
  let right₁ := A ◁ (B₁ ◁ (D₂ ◁ (sigmaHG ▷ F)))
  let right₁' := A ◁ ((((B₁ ≫ D₂) ◁ sigmaHG) ▷ F))
  let right₂ := (A ◁ (((sigmaGF ▷ E₂) ▷ C₃))) ▷ F
  let right₂' := A ◁ ((sigmaGF ▷ (E₂ ≫ C₃)) ▷ F)
  have hLFInner : HEq ((sigmaGF ▷ C₂) ▷ E₁) (sigmaGF ▷ (C₂ ≫ E₁)) :=
    (whiskerRight_comp_heq sigmaGF C₂ E₁).symm
  have hLFSrc₀ : ((B₁ ≫ D₂) ≫ C₂) ≫ E₁ =
      (B₁ ≫ D₂) ≫ (C₂ ≫ E₁) :=
    Bicategory.Strict.assoc (B₁ ≫ D₂) C₂ E₁
  have hLFTgt₀ : ((Q ≫ G) ≫ C₂) ≫ E₁ =
      (Q ≫ G) ≫ (C₂ ≫ E₁) :=
    Bicategory.Strict.assoc (Q ≫ G) C₂ E₁
  have hLFTail : HEq (((sigmaGF ▷ C₂) ▷ E₁) ▷ F)
      ((sigmaGF ▷ (C₂ ≫ E₁)) ▷ F) :=
    Bicategory.heq_whiskerRight hLFSrc₀ hLFTgt₀ rfl hLFInner
  have hLFSrc : ((((B₁ ≫ D₂) ≫ C₂) ≫ E₁) ≫ F) =
      (((B₁ ≫ D₂) ≫ (C₂ ≫ E₁)) ≫ F) :=
    congrArg (fun Z => Z ≫ F) hLFSrc₀
  have hLFTgt : ((((Q ≫ G) ≫ C₂) ≫ E₁) ≫ F) =
      (((Q ≫ G) ≫ (C₂ ≫ E₁)) ≫ F) :=
    congrArg (fun Z => Z ≫ F) hLFTgt₀
  have hLF : HEq left₁ left₁' :=
    Bicategory.heq_whiskerLeft rfl hLFSrc hLFTgt hLFTail
  have hLSInner : HEq (((Q ≫ G) ◁ sigmaHG) ▷ F)
      (Q ◁ (G ◁ (sigmaHG ▷ F))) :=
    (whisker_assoc_heq (Q ≫ G) sigmaHG F).trans
      (comp_whiskerLeft_heq Q G (sigmaHG ▷ F))
  have hLSSrc₀ : (((Q ≫ G) ≫ (C₂ ≫ E₁)) ≫ F) =
      Q ≫ (G ≫ ((C₂ ≫ E₁) ≫ F)) :=
    (Bicategory.Strict.assoc (Q ≫ G) (C₂ ≫ E₁) F).trans
      (Bicategory.Strict.assoc Q G ((C₂ ≫ E₁) ≫ F))
  have hLSTgt₀ : (((Q ≫ G) ≫ (E₂ ≫ C₃)) ≫ F) =
      Q ≫ (G ≫ ((E₂ ≫ C₃) ≫ F)) :=
    (Bicategory.Strict.assoc (Q ≫ G) (E₂ ≫ C₃) F).trans
      (Bicategory.Strict.assoc Q G ((E₂ ≫ C₃) ≫ F))
  have hLS : HEq left₂ left₂' :=
    (Bicategory.heq_whiskerLeft rfl hLSSrc₀ hLSTgt₀ hLSInner).symm
  have hRFInner : HEq (((B₁ ≫ D₂) ◁ sigmaHG) ▷ F)
      (B₁ ◁ (D₂ ◁ (sigmaHG ▷ F))) :=
    (whisker_assoc_heq (B₁ ≫ D₂) sigmaHG F).trans
      (comp_whiskerLeft_heq B₁ D₂ (sigmaHG ▷ F))
  have hRFSrc₀ : (((B₁ ≫ D₂) ≫ (C₂ ≫ E₁)) ≫ F) =
      B₁ ≫ (D₂ ≫ ((C₂ ≫ E₁) ≫ F)) :=
    (Bicategory.Strict.assoc (B₁ ≫ D₂) (C₂ ≫ E₁) F).trans
      (Bicategory.Strict.assoc B₁ D₂ ((C₂ ≫ E₁) ≫ F))
  have hRFTgt₀ : (((B₁ ≫ D₂) ≫ (E₂ ≫ C₃)) ≫ F) =
      B₁ ≫ (D₂ ≫ ((E₂ ≫ C₃) ≫ F)) :=
    (Bicategory.Strict.assoc (B₁ ≫ D₂) (E₂ ≫ C₃) F).trans
      (Bicategory.Strict.assoc B₁ D₂ ((E₂ ≫ C₃) ≫ F))
  have hRF : HEq right₁ right₁' :=
    (Bicategory.heq_whiskerLeft rfl hRFSrc₀ hRFTgt₀ hRFInner).symm
  let rawGF := (sigmaGF ▷ E₂) ▷ C₃
  have hRSInner : HEq rawGF (sigmaGF ▷ (E₂ ≫ C₃)) :=
    (whiskerRight_comp_heq sigmaGF E₂ C₃).symm
  have hRSSrc₀ : ((B₁ ≫ D₂) ≫ E₂) ≫ C₃ =
      (B₁ ≫ D₂) ≫ (E₂ ≫ C₃) :=
    Bicategory.Strict.assoc (B₁ ≫ D₂) E₂ C₃
  have hRSTgt₀ : ((Q ≫ G) ≫ E₂) ≫ C₃ =
      (Q ≫ G) ≫ (E₂ ≫ C₃) :=
    Bicategory.Strict.assoc (Q ≫ G) E₂ C₃
  have hRSTail : HEq (rawGF ▷ F) ((sigmaGF ▷ (E₂ ≫ C₃)) ▷ F) :=
    Bicategory.heq_whiskerRight hRSSrc₀ hRSTgt₀ rfl hRSInner
  have hRSLift : HEq (A ◁ (rawGF ▷ F)) right₂' :=
    Bicategory.heq_whiskerLeft rfl
      (congrArg (fun Z => Z ≫ F) hRSSrc₀)
      (congrArg (fun Z => Z ≫ F) hRSTgt₀) hRSTail
  have hRS : HEq right₂ right₂' :=
    (whisker_assoc_heq A rawGF F).trans hRSLift
  have hExchange := Bicategory.whisker_exchange sigmaGF sigmaHG
  have hExchangeLift := congrArg (fun Γ => A ◁ (Γ ▷ F)) hExchange
  have hExchangeExpanded : right₁' ≫ right₂' = left₁' ≫ left₂' := by
    simpa only [right₁', right₂', left₁', left₂',
      whiskerLeft_comp, comp_whiskerRight] using hExchangeLift
  have hLFSource := congrArg (fun Z => A ≫ Z) hLFSrc
  have hLFTarget := congrArg (fun Z => A ≫ Z) hLFTgt
  have hLSSource := (congrArg (fun Z => A ≫ Z) hLSSrc₀).symm
  have hLSTarget := (congrArg (fun Z => A ≫ Z) hLSTgt₀).symm
  have hRFSource := (congrArg (fun Z => A ≫ Z) hRFSrc₀).symm
  have hRFTarget := (congrArg (fun Z => A ≫ Z) hRFTgt₀).symm
  have hRSSource : (A ≫ (((B₁ ≫ D₂) ≫ E₂) ≫ C₃)) ≫ F =
      A ≫ (((B₁ ≫ D₂) ≫ (E₂ ≫ C₃)) ≫ F) :=
    (Bicategory.Strict.assoc A (((B₁ ≫ D₂) ≫ E₂) ≫ C₃) F).trans
      (congrArg (fun Z => A ≫ Z) (congrArg (fun Z => Z ≫ F) hRSSrc₀))
  have hRSTarget : (A ≫ (((Q ≫ G) ≫ E₂) ≫ C₃)) ≫ F =
      A ≫ (((Q ≫ G) ≫ (E₂ ≫ C₃)) ≫ F) :=
    (Bicategory.Strict.assoc A (((Q ≫ G) ≫ E₂) ≫ C₃) F).trans
      (congrArg (fun Z => A ≫ Z) (congrArg (fun Z => Z ≫ F) hRSTgt₀))
  have mL : (A ≫ ((((Q ≫ G) ≫ C₂) ≫ E₁) ≫ F)) =
      A ≫ (Q ≫ (G ≫ ((C₂ ≫ E₁) ≫ F))) :=
    hLFTarget.trans hLSSource.symm
  have mR : A ≫ (B₁ ≫ (D₂ ≫ ((E₂ ≫ C₃) ≫ F))) =
      (A ≫ (((B₁ ≫ D₂) ≫ E₂) ≫ C₃)) ≫ F :=
    hRFTarget.trans hRSSource.symm
  have hMidL : HEq (eqToHom mL)
      (𝟙 (A ≫ (((Q ≫ G) ≫ (C₂ ≫ E₁)) ≫ F))) :=
    (eqToHom_heq_id_cod _ _ mL).trans (id_heq_of_eq hLSSource)
  have hMidR : HEq (eqToHom mR)
      (𝟙 (A ≫ (((B₁ ≫ D₂) ≫ (E₂ ≫ C₃)) ≫ F))) :=
    (eqToHom_heq_id_cod _ _ mR).trans (id_heq_of_eq hRSSource)
  let residualL := left₁ ≫ eqToHom mL ≫ left₂
  let residualR := right₁ ≫ eqToHom mR ≫ right₂
  have hResidualL : HEq residualL (left₁' ≫ left₂') := by
    have hPast := CategoryTheory.groupedPasting₃_heq hLFSource hLFTarget hLSSource hLSTarget
      hLF hMidL hLS
    simpa only [residualL, Category.id_comp] using hPast
  have hResidualR : HEq residualR (right₁' ≫ right₂') := by
    have hPast := CategoryTheory.groupedPasting₃_heq hRFSource hRFTarget hRSSource hRSTarget
      hRF hMidR hRS
    simpa only [residualR, Category.id_comp] using hPast
  have hResidual : HEq residualL residualR :=
    hResidualL.trans (heq_of_eq hExchangeExpanded.symm) |>.trans hResidualR.symm
  have h₁ := congrArg (fun Z => A ≫ Z) hCommonSrc
  have h₂ := congrArg (fun Z => A ≫ Z) hCommonTgt
  have h₃ := hLFSource.trans hRFSource.symm
  have h₄ := hLSTarget.trans hRSTarget.symm
  let prefixL := eqToHom eAssoc ≫ eqToHom eL₀
  let prefixR := eqToHom eR₀
  have hPrefixL : HEq prefixL (𝟙 start) := by
    dsimp [prefixL]
    rw [eqToHom_trans]
    exact eqToHom_heq_id_dom _ _ _
  have hPrefixR : HEq prefixR (𝟙 start) := by
    dsimp [prefixR]
    exact eqToHom_heq_id_dom _ _ _
  have hC₀ : HEq prefixL prefixR := hPrefixL.trans hPrefixR.symm
  have hC₁ : HEq (eqToHom eL₁) (eqToHom eR₁) :=
    (eqToHom_heq_id_dom _ _ eL₁).trans
      ((id_heq_of_eq h₂).trans (eqToHom_heq_id_dom _ _ eR₁).symm)
  have hC₂ : HEq (eqToHom eL₂) (eqToHom eR₂) :=
    (eqToHom_heq_id_cod _ _ eL₂).trans (eqToHom_heq_id_cod _ _ eR₂).symm
  have hTail₂ := heq_comp h₃ h₄ rfl hResidual hC₂
  have hTail₁ := heq_comp h₂ h₃ rfl hC₁ hTail₂
  have hTail₀ := heq_comp h₁ h₂ rfl hCommon hTail₁
  have hPackets := heq_comp rfl h₁ rfl hC₀ hTail₀
  let flatL := eqToHom eAssoc ≫ eqToHom eL₀ ≫ commonL ≫ eqToHom eL₁ ≫
    left₁ ≫ eqToHom mL ≫ left₂ ≫ eqToHom eL₂
  let flatR := eqToHom eR₀ ≫ commonR ≫ eqToHom eR₁ ≫
    right₁ ≫ eqToHom mR ≫ right₂ ≫ eqToHom eR₂
  have hFlattenL :
      prefixL ≫ commonL ≫ eqToHom eL₁ ≫ residualL ≫ eqToHom eL₂ = flatL := by
    dsimp [prefixL, residualL, flatL]
    simp only [Category.assoc]
  have hFlattenR :
      prefixR ≫ commonR ≫ eqToHom eR₁ ≫ residualR ≫ eqToHom eR₂ = flatR := by
    dsimp [prefixR, residualR, flatR]
    simp only [Category.assoc]
  have hFlat : HEq flatL flatR :=
    (heq_of_eq hFlattenL).symm.trans hPackets |>.trans (heq_of_eq hFlattenR)
  apply eq_of_heq
  simp only [flatL, flatR, commonL, commonR,
    left₁, left₂, right₁, right₂, sigmaHF, sigmaGF, sigmaHG,
    A, B₁, C₁, D₁, D₂, C₂, E₁, E₂, C₃, F, Q, G, start,
    triCompMap] at hFlat
  exact hFlat

/-- The 2-cell map respects left unitors, via the tensorator unit law. -/
private theorem triCompLeftUnitor {p q : (a ⟶ b) × (b ⟶ c)} (f : p ⟶ q) :
    triCompMap₂ (λ_ f).hom =
      (triCompMapComp (𝟙 p) f).hom ≫ (triCompMapId p).hom ▷ triCompMap f ≫
        (λ_ (triCompMap f)).hom := by
  change (triCompPrelax a b c).map₂ (λ_ f).hom = _
  simp only [Bicategory.Strict.leftUnitor_eqToIso, eqToIso.hom,
    PrelaxFunctor.map₂_eqToHom]
  simp only [triCompMapComp, triCompMapId, triCompMap,
    Bicategory.Prod.uniformProd_id_eq, Iso.trans_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom,
    GrayCategory.tensorator_id_right, Bicategory.Strict.associator_eqToIso,
    bicategoricalComp, eqToIso.hom, eqToIso.inv,
    comp_whiskerRight, whiskerLeft_comp, Category.assoc,
    Bicategory.eqToHom_whiskerRight, Bicategory.whiskerLeft_eqToHom,
    eqToHom_trans]
  simp only [BicategoricalCoherence.iso,
    Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
    eqToIso.hom, eqToIso.inv, comp_whiskerRight, whiskerLeft_comp,
    Bicategory.eqToHom_whiskerRight, Bicategory.whiskerLeft_eqToHom,
    Category.assoc, eqToHom_trans]
  simp only [whiskerLeft_id, id_whiskerRight, Category.id_comp,
    eqToHom_trans]
  rfl

/-- The 2-cell map respects right unitors, via the tensorator unit law. -/
private theorem triCompRightUnitor {p q : (a ⟶ b) × (b ⟶ c)} (f : p ⟶ q) :
    triCompMap₂ (ρ_ f).hom =
      (triCompMapComp f (𝟙 q)).hom ≫ triCompMap f ◁ (triCompMapId q).hom ≫
        (ρ_ (triCompMap f)).hom := by
  change (triCompPrelax a b c).map₂ (ρ_ f).hom = _
  simp only [Bicategory.Strict.rightUnitor_eqToIso, eqToIso.hom,
    PrelaxFunctor.map₂_eqToHom]
  simp only [triCompMapComp, triCompMapId, triCompMap,
    Bicategory.Prod.uniformProd_id_eq, Iso.trans_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom,
    GrayCategory.tensorator_id_left, Bicategory.Strict.associator_eqToIso,
    bicategoricalComp, eqToIso.hom, eqToIso.inv,
    comp_whiskerRight, whiskerLeft_comp, Category.assoc,
    Bicategory.eqToHom_whiskerRight, Bicategory.whiskerLeft_eqToHom,
    eqToHom_trans]
  simp only [BicategoricalCoherence.iso,
    Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
    eqToIso.hom, eqToIso.inv, comp_whiskerRight, whiskerLeft_comp,
    Bicategory.eqToHom_whiskerRight, Bicategory.whiskerLeft_eqToHom,
    Category.assoc, eqToHom_trans]
  simp only [whiskerLeft_id, id_whiskerRight, Category.id_comp,
    eqToHom_trans]
  rfl

/-- Gray composition as a pseudofunctor between hom-bicategories.
Its compositor crosses the second first-factor cell past the first second-factor cell
using the Gray tensorator. The computational fields are exposed directly. -/
def compPseudofunctor (a b c : B) :
    ((a ⟶ b) × (b ⟶ c)) ⥤ᵖ (a ⟶ c) where
  obj p := p.1 ≫ p.2
  map {p q} u := (u.1 ▷ₖ p.2) ≫ (q.1 ◁ₖ u.2)
  map₂ {p q} {u v} Γ :=
    ((Γ.1 ▷₃ₖ p.2) ▷ (q.1 ◁ₖ u.2)) ≫ ((v.1 ▷ₖ p.2) ◁ (q.1 ◁₃ₖ Γ.2))
  map₂_id u := by exact triCompMap₂_id u
  map₂_comp Γ Δ := by exact triCompMap₂_comp Γ Δ
  mapId p := eqToIso (by exact triCompMapId_eq p)
  mapComp u v :=
    eqToIso (by exact triCompMapComp_eq u v) ≪≫
      (α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _).symm) ≪≫
      whiskerLeftIso _ (whiskerRightIso (GrayCategory.tensorator v.1 u.2) _) ≪≫
      (whiskerLeftIso _ (α_ _ _ _) ≪≫ (α_ _ _ _).symm)
  map₂_whisker_left := by exact triCompWhiskerLeft
  map₂_whisker_right := by exact triCompWhiskerRight
  map₂_associator f g h := by exact triCompAssociator f g h
  map₂_left_unitor f := by exact triCompLeftUnitor f
  map₂_right_unitor f := by exact triCompRightUnitor f

/-- The explicit tricategory structure associated to a component Gray-category. -/
@[reducible]
noncomputable def toTricategoryStruct (B : Type u) [GrayCategory.{x, w, v} B] :
    TricategoryStruct.{x, w, v, u} B where
  toQuiver := (inferInstance : Quiver.{v} B)
  homBicategory a b := GrayCategoryStruct.homBicategory a b
  id' a := 𝟙 a
  comp' := fun {a b c} => compPseudofunctor a b c

@[simp]
theorem toTricategoryStruct_id (a : B) :
    (toTricategoryStruct B).id' a = 𝟙 a :=
  rfl

@[simp]
theorem toTricategoryStruct_comp_obj (p : (a ⟶ b) × (b ⟶ c)) :
    (toTricategoryStruct B).comp'.obj p = p.1 ≫ p.2 :=
  rfl

@[simp]
theorem toTricategoryStruct_comp_map {p q : (a ⟶ b) × (b ⟶ c)} (u : p ⟶ q) :
    (toTricategoryStruct B).comp'.map u = (u.1 ▷ₖ p.2) ≫ (q.1 ◁ₖ u.2) :=
  rfl

@[simp]
theorem toTricategoryStruct_comp_map₂ {p q : (a ⟶ b) × (b ⟶ c)} {u v : p ⟶ q}
    (Γ : u ⟶ v) :
    (toTricategoryStruct B).comp'.map₂ Γ =
      ((Γ.1 ▷₃ₖ p.2) ▷ (q.1 ◁ₖ u.2)) ≫ ((v.1 ▷ₖ p.2) ◁ (q.1 ◁₃ₖ Γ.2)) :=
  rfl

@[simp]
theorem toTricategoryStruct_comp_mapId (p : (a ⟶ b) × (b ⟶ c)) :
    (toTricategoryStruct B).comp'.mapId p =
      eqToIso (show (𝟙 p.1 ▷ₖ p.2) ≫ (p.1 ◁ₖ 𝟙 p.2) = 𝟙 (p.1 ≫ p.2) by
        simp [whiskerR_id₂, whiskerL_id₂]) :=
  rfl

@[simp]
theorem toTricategoryStruct_comp_mapComp {p q r : (a ⟶ b) × (b ⟶ c)}
    (u : p ⟶ q) (v : q ⟶ r) :
    (toTricategoryStruct B).comp'.mapComp u v =
      eqToIso (show ((u.1 ≫ v.1) ▷ₖ p.2) ≫ (r.1 ◁ₖ (u.2 ≫ v.2)) =
        ((u.1 ▷ₖ p.2) ≫ (v.1 ▷ₖ p.2)) ≫ ((r.1 ◁ₖ u.2) ≫ (r.1 ◁ₖ v.2)) by
        rw [whiskerR_comp₂, whiskerL_comp₂]) ≪≫
      (α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _).symm) ≪≫
      whiskerLeftIso _ (whiskerRightIso (GrayCategory.tensorator v.1 u.2) _) ≪≫
      (whiskerLeftIso _ (α_ _ _ _) ≪≫ (α_ _ _ _).symm) :=
  rfl

set_option linter.style.haveILetI false in
private theorem triAssocNaturality_eq (a b c d : B)
    {X Y : TricategoryStruct.Hom₃ B a b c d} (f : X ⟶ Y) :
    letI := toTricategoryStruct B;
    (TricategoryStruct.compL a b c d).map f ≫
        eqToHom (Category.assoc Y.1 Y.2.1 Y.2.2) =
      eqToHom (Category.assoc X.1 X.2.1 X.2.2) ≫
        (TricategoryStruct.compR a b c d).map f := by
  letI := toTricategoryStruct B
  simp only [TricategoryStruct.compL_map_component,
    TricategoryStruct.compR_map_component]
  change ((((f.1 ▷ₖ X.2.1) ≫ (Y.1 ◁ₖ f.2.1)) ▷ₖ X.2.2) ≫
        ((Y.1 ≫ Y.2.1) ◁ₖ f.2.2)) ≫
        eqToHom (Category.assoc Y.1 Y.2.1 Y.2.2) =
      eqToHom (Category.assoc X.1 X.2.1 X.2.2) ≫
        ((f.1 ▷ₖ (X.2.1 ≫ X.2.2)) ≫
          (Y.1 ◁ₖ ((f.2.1 ▷ₖ X.2.2) ≫ (Y.2.1 ◁ₖ f.2.2))))
  have e1 : ((((f.1 ▷ₖ X.2.1) ≫ (Y.1 ◁ₖ f.2.1)) ▷ₖ X.2.2)) =
      (((f.1 ▷ₖ X.2.1) ▷ₖ X.2.2) ≫ ((Y.1 ◁ₖ f.2.1) ▷ₖ X.2.2)) :=
    GrayCategoryOps.whiskerR_comp₂ _ _ _
  have e2 : (Y.1 ◁ₖ ((f.2.1 ▷ₖ X.2.2) ≫ (Y.2.1 ◁ₖ f.2.2))) =
      ((Y.1 ◁ₖ (f.2.1 ▷ₖ X.2.2)) ≫ (Y.1 ◁ₖ (Y.2.1 ◁ₖ f.2.2))) :=
    GrayCategoryOps.whiskerL_comp₂ _ _ _
  have e3 : ((Y.1 ≫ Y.2.1) ◁ₖ f.2.2) =
      (eqToHom (Category.assoc Y.1 Y.2.1 X.2.2) ≫
        (Y.1 ◁ₖ (Y.2.1 ◁ₖ f.2.2)) ≫
        eqToHom (Category.assoc Y.1 Y.2.1 Y.2.2).symm) :=
    GrayCategoryOps.comp_whiskerL _ _ _
  have e4 : (f.1 ▷ₖ (X.2.1 ≫ X.2.2)) =
      (eqToHom (Category.assoc X.1 X.2.1 X.2.2).symm ≫
        ((f.1 ▷ₖ X.2.1) ▷ₖ X.2.2) ≫
        eqToHom (Category.assoc Y.1 X.2.1 X.2.2)) :=
    GrayCategoryOps.whiskerR_comp _ _ _
  have e5 : (((Y.1 ◁ₖ f.2.1) ▷ₖ X.2.2)) =
      (eqToHom (Category.assoc Y.1 X.2.1 X.2.2) ≫
        (Y.1 ◁ₖ (f.2.1 ▷ₖ X.2.2)) ≫
        eqToHom (Category.assoc Y.1 Y.2.1 X.2.2).symm) :=
    GrayCategoryOps.whiskerL_whiskerR _ _ _
  have cXh : (eqToIso (Category.assoc X.1 X.2.1 X.2.2)).hom =
      eqToHom (Category.assoc X.1 X.2.1 X.2.2) := rfl
  have cXi : (eqToIso (Category.assoc X.1 X.2.1 X.2.2)).inv =
      eqToHom (Category.assoc X.1 X.2.1 X.2.2).symm := rfl
  have cYh : (eqToIso (Category.assoc Y.1 Y.2.1 X.2.2)).hom =
      eqToHom (Category.assoc Y.1 Y.2.1 X.2.2) := rfl
  have cYi : (eqToIso (Category.assoc Y.1 Y.2.1 X.2.2)).inv =
      eqToHom (Category.assoc Y.1 Y.2.1 X.2.2).symm := rfl
  have cYYh : (eqToIso (Category.assoc Y.1 Y.2.1 Y.2.2)).hom =
      eqToHom (Category.assoc Y.1 Y.2.1 Y.2.2) := rfl
  have cYYi : (eqToIso (Category.assoc Y.1 Y.2.1 Y.2.2)).inv =
      eqToHom (Category.assoc Y.1 Y.2.1 Y.2.2).symm := rfl
  have La : eqToHom (Category.assoc X.1 X.2.1 X.2.2) ≫
      eqToHom (Category.assoc X.1 X.2.1 X.2.2).symm = 𝟙 _ := by
    rw [← cXh, ← cXi, Iso.hom_inv_id]
  have Lb : eqToHom (Category.assoc Y.1 Y.2.1 X.2.2).symm ≫
      eqToHom (Category.assoc Y.1 Y.2.1 X.2.2) = 𝟙 _ := by
    rw [← cYi, ← cYh, Iso.inv_hom_id]
  have Lc : eqToHom (Category.assoc Y.1 Y.2.1 Y.2.2).symm ≫
      eqToHom (Category.assoc Y.1 Y.2.1 Y.2.2) = 𝟙 _ := by
    rw [← cYYi, ← cYYh, Iso.inv_hom_id]
  have LM2 : (Y.1 ◁ₖ (f.2.1 ▷ₖ X.2.2)) ≫
      eqToHom (Category.assoc Y.1 Y.2.1 X.2.2).symm ≫
      eqToHom (Category.assoc Y.1 Y.2.1 X.2.2) ≫
      (Y.1 ◁ₖ (Y.2.1 ◁ₖ f.2.2)) ≫
      eqToHom (Category.assoc Y.1 Y.2.1 Y.2.2).symm ≫
      eqToHom (Category.assoc Y.1 Y.2.1 Y.2.2) =
      (Y.1 ◁ₖ (f.2.1 ▷ₖ X.2.2)) ≫ (Y.1 ◁ₖ (Y.2.1 ◁ₖ f.2.2)) ≫
      eqToHom (Category.assoc Y.1 Y.2.1 Y.2.2).symm ≫
      eqToHom (Category.assoc Y.1 Y.2.1 Y.2.2) := by
    simp only [← Category.assoc
      (eqToHom (Category.assoc Y.1 Y.2.1 X.2.2).symm)
      (eqToHom (Category.assoc Y.1 Y.2.1 X.2.2)), Lb, Category.id_comp]
  have LE : (Y.1 ◁ₖ (Y.2.1 ◁ₖ f.2.2)) ≫
      eqToHom (Category.assoc Y.1 Y.2.1 Y.2.2).symm ≫
      eqToHom (Category.assoc Y.1 Y.2.1 Y.2.2) =
      (Y.1 ◁ₖ (Y.2.1 ◁ₖ f.2.2)) := by
    rw [Lc, Category.comp_id]
  have LFfull : eqToHom (Category.assoc X.1 X.2.1 X.2.2) ≫
      eqToHom (Category.assoc X.1 X.2.1 X.2.2).symm ≫
      ((f.1 ▷ₖ X.2.1) ▷ₖ X.2.2) ≫
      eqToHom (Category.assoc Y.1 X.2.1 X.2.2) ≫
      (Y.1 ◁ₖ (f.2.1 ▷ₖ X.2.2)) ≫ (Y.1 ◁ₖ (Y.2.1 ◁ₖ f.2.2)) =
      ((f.1 ▷ₖ X.2.1) ▷ₖ X.2.2) ≫
      eqToHom (Category.assoc Y.1 X.2.1 X.2.2) ≫
      (Y.1 ◁ₖ (f.2.1 ▷ₖ X.2.2)) ≫ (Y.1 ◁ₖ (Y.2.1 ◁ₖ f.2.2)) := by
    simp only [← Category.assoc
      (eqToHom (Category.assoc X.1 X.2.1 X.2.2))
      (eqToHom (Category.assoc X.1 X.2.1 X.2.2).symm), La, Category.id_comp]
  simp only [e1, e2, e3, e4, e5]
  simp only [Category.assoc]
  simp only [LM2, LFfull]
  simp only [LE]

set_option linter.style.haveILetI false in
private theorem triAssocMap_heq (a b c d : B)
    {X Y : TricategoryStruct.Hom₃ B a b c d} (f : X ⟶ Y) :
    letI := toTricategoryStruct B;
    HEq ((TricategoryStruct.compL a b c d).map f)
      ((TricategoryStruct.compR a b c d).map f) := by
  letI := toTricategoryStruct B
  simp only [TricategoryStruct.compL_map_component,
    TricategoryStruct.compR_map_component]
  change HEq
    (((((f.1 ▷ₖ X.2.1) ≫ (Y.1 ◁ₖ f.2.1)) ▷ₖ X.2.2) ≫
      ((Y.1 ≫ Y.2.1) ◁ₖ f.2.2)))
    ((f.1 ▷ₖ (X.2.1 ≫ X.2.2)) ≫
      (Y.1 ◁ₖ ((f.2.1 ▷ₖ X.2.2) ≫ (Y.2.1 ◁ₖ f.2.2))))
  rw [GrayCategoryOps.whiskerR_comp₂, GrayCategoryOps.whiskerL_comp₂]
  simp only [Bicategory.Strict.assoc]
  have hA : HEq (((f.1 ▷ₖ X.2.1) ▷ₖ X.2.2))
      (f.1 ▷ₖ (X.2.1 ≫ X.2.2)) :=
    (gray_whiskerR_comp_heq f.1 X.2.1 X.2.2).symm
  have hB : HEq (((Y.1 ◁ₖ f.2.1) ▷ₖ X.2.2))
      (Y.1 ◁ₖ (f.2.1 ▷ₖ X.2.2)) :=
    gray_whiskerL_whiskerR_heq Y.1 f.2.1 X.2.2
  have hC : HEq ((Y.1 ≫ Y.2.1) ◁ₖ f.2.2)
      (Y.1 ◁ₖ (Y.2.1 ◁ₖ f.2.2)) :=
    gray_comp_whiskerL_heq Y.1 Y.2.1 f.2.2
  have hBC : HEq
      ((((Y.1 ◁ₖ f.2.1) ▷ₖ X.2.2) ≫ ((Y.1 ≫ Y.2.1) ◁ₖ f.2.2)))
      ((Y.1 ◁ₖ (f.2.1 ▷ₖ X.2.2)) ≫
        (Y.1 ◁ₖ (Y.2.1 ◁ₖ f.2.2))) :=
    Bicategory.heq_bicat_comp (H := (a ⟶ d))
      (f := ((Y.1 ◁ₖ f.2.1) ▷ₖ X.2.2))
      (g := ((Y.1 ≫ Y.2.1) ◁ₖ f.2.2))
      (f' := Y.1 ◁ₖ (f.2.1 ▷ₖ X.2.2))
      (g' := Y.1 ◁ₖ (Y.2.1 ◁ₖ f.2.2))
      (Category.assoc Y.1 X.2.1 X.2.2)
      (Category.assoc Y.1 Y.2.1 X.2.2)
      (Category.assoc Y.1 Y.2.1 Y.2.2) (hf := hB) (hg := hC)
  exact Bicategory.heq_bicat_comp (H := (a ⟶ d))
    (f := ((f.1 ▷ₖ X.2.1) ▷ₖ X.2.2))
    (g := (((Y.1 ◁ₖ f.2.1) ▷ₖ X.2.2) ≫
      ((Y.1 ≫ Y.2.1) ◁ₖ f.2.2)))
    (f' := f.1 ▷ₖ (X.2.1 ≫ X.2.2))
    (g' := (Y.1 ◁ₖ (f.2.1 ▷ₖ X.2.2)) ≫
      (Y.1 ◁ₖ (Y.2.1 ◁ₖ f.2.2)))
    (Category.assoc X.1 X.2.1 X.2.2)
    (Category.assoc Y.1 X.2.1 X.2.2)
    (Category.assoc Y.1 Y.2.1 Y.2.2) (hf := hA) (hg := hBC)

set_option linter.style.haveILetI false in
private theorem triAssocMap₂_heq (a b c d : B)
    {X Y : TricategoryStruct.Hom₃ B a b c d} {f g : X ⟶ Y} (Γ : f ⟶ g) :
    letI := toTricategoryStruct B;
    HEq ((TricategoryStruct.compL a b c d).map₂ Γ)
      ((TricategoryStruct.compR a b c d).map₂ Γ) := by
  letI := toTricategoryStruct B
  simp only [TricategoryStruct.compL_map₂_component,
    TricategoryStruct.compR_map₂_component]
  change HEq ((toTricategoryStruct B).comp'.map₂
      (Prod.mkHom ((toTricategoryStruct B).comp'.map₂
          (Prod.mkHom Γ.1 Γ.2.1 : (f.1, f.2.1) ⟶ (g.1, g.2.1))) Γ.2.2 :
        (Prod.mkHom ((toTricategoryStruct B).comp'.map (Prod.mkHom f.1 f.2.1)) f.2.2) ⟶
          (Prod.mkHom ((toTricategoryStruct B).comp'.map
            (Prod.mkHom g.1 g.2.1)) g.2.2)))
    ((toTricategoryStruct B).comp'.map₂
      (Prod.mkHom Γ.1 ((toTricategoryStruct B).comp'.map₂
          (Prod.mkHom Γ.2.1 Γ.2.2 : f.2 ⟶ g.2)) :
        (Prod.mkHom f.1 ((toTricategoryStruct B).comp'.map f.2)) ⟶
          (Prod.mkHom g.1 ((toTricategoryStruct B).comp'.map g.2))))
  rw [toTricategoryStruct_comp_map₂, toTricategoryStruct_comp_map₂,
    toTricategoryStruct_comp_map₂, toTricategoryStruct_comp_map₂]
  simp_rw [toTricategoryStruct_comp_obj, toTricategoryStruct_comp_map]
  simp only [GrayCategoryOps.whiskerR₃_comp, GrayCategoryOps.whiskerL₃_comp,
    comp_whiskerRight, whiskerLeft_comp]
  let m₁ : X ⟶ Y := (g.1, f.2.1, f.2.2)
  let m₂ : X ⟶ Y := (g.1, g.2.1, f.2.2)
  have h₀ := triAssocMap_heq a b c d f
  have h₁ := triAssocMap_heq a b c d m₁
  have h₂ := triAssocMap_heq a b c d m₂
  have h₃ := triAssocMap_heq a b c d g
  exact heq_vcomp₃_full (D := (a ⟶ d))
    (Category.assoc X.1 X.2.1 X.2.2) (Category.assoc Y.1 Y.2.1 Y.2.2)
    h₀ h₁ h₂ h₃
    (gray_assocFirst_heq Γ.1 f.2.1 f.2.2)
    (gray_assocMiddle_heq g.1 Γ.2.1 f.2.2)
    (gray_assocLast_heq g.1 g.2.1 Γ.2.2)

private theorem triCompMapComp_hom_heq
    {p q r : (a ⟶ b) × (b ⟶ c)} (f : p ⟶ q) (g : q ⟶ r) :
    HEq ((compPseudofunctor a b c).mapComp f g).hom
      ((f.1 ▷ₖ p.2) ◁
        ((GrayCategory.tensorator g.1 f.2).hom ▷ (r.1 ◁ₖ g.2))) := by
  simp only [compPseudofunctor, Iso.trans_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.symm_hom,
    Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv]
  simp only [Category.assoc, Bicategory.whiskerLeft_eqToHom]
  exact (eqToHom_comp_heq ..).trans
    ((eqToHom_comp_heq ..).trans
      ((eqToHom_comp_heq ..).trans
        ((heq_of_eq (Category.assoc _ _ _).symm).trans
          ((comp_eqToHom_heq ..).trans (comp_eqToHom_heq ..)))))

private theorem triCompMapComp_coreSrc_eq
    {p q r : (a ⟶ b) × (b ⟶ c)} (f : p ⟶ q) (g : q ⟶ r) :
    triCompMap (f ≫ g) =
      (f.1 ▷ₖ p.2) ≫
        (((g.1 ▷ₖ p.2) ≫ (r.1 ◁ₖ f.2)) ≫ (r.1 ◁ₖ g.2)) := by
  rw [triCompMapComp_eq]
  simp only [Bicategory.Strict.assoc]

private theorem triCompMapComp_coreTgt_eq
    {p q r : (a ⟶ b) × (b ⟶ c)} (f : p ⟶ q) (g : q ⟶ r) :
    triCompMap f ≫ triCompMap g =
      (f.1 ▷ₖ p.2) ≫
        (((q.1 ◁ₖ f.2) ≫ (g.1 ▷ₖ q.2)) ≫ (r.1 ◁ₖ g.2)) := by
  simp only [triCompMap, Bicategory.Strict.assoc]

private theorem grayWhiskerR₃_heq_of_heq
    {f g : a ⟶ b} {p q p' q' : f ⟶ g}
    (hp : p = p') (hq : q = q') {A : p ⟶ q} {A' : p' ⟶ q'}
    (hA : HEq A A') (k : b ⟶ c) : HEq (A ▷₃ₖ k) (A' ▷₃ₖ k) := by
  subst hp
  subst hq
  exact heq_of_eq (congrArg (fun T => T ▷₃ₖ k) (eq_of_heq hA))

private theorem grayWhiskerL₃_heq_of_heq
    (k : a ⟶ b) {f g : b ⟶ c} {p q p' q' : f ⟶ g}
    (hp : p = p') (hq : q = q') {A : p ⟶ q} {A' : p' ⟶ q'}
    (hA : HEq A A') : HEq (k ◁₃ₖ A) (k ◁₃ₖ A') := by
  subst hp
  subst hq
  exact heq_of_eq (congrArg (fun T => k ◁₃ₖ T) (eq_of_heq hA))

private theorem tensorator_whiskerR₃_heq {d : B}
    {f f' : a ⟶ b} {g g' : b ⟶ c} (A : f ⟶ f') (T : g ⟶ g')
    (k : c ⟶ d) :
    HEq ((GrayCategory.tensorator A T).hom ▷₃ₖ k)
      (GrayCategory.tensorator A (T ▷ₖ k)).hom := by
  rw [GrayCategory.tensorator_whiskerR₃]
  have hRight : HEq
      ((GrayCategory.tensorator A (T ▷ₖ k)).hom ▷
        eqToHom (Category.assoc f' g' k).symm)
      (GrayCategory.tensorator A (T ▷ₖ k)).hom :=
    Bicategory.whiskerRight_eqToHom_HEq _ _
  have hMiddle : HEq
      (eqToHom (Category.assoc f g k) ◁
        ((GrayCategory.tensorator A (T ▷ₖ k)).hom ▷
          eqToHom (Category.assoc f' g' k).symm))
      (GrayCategory.tensorator A (T ▷ₖ k)).hom :=
    (Bicategory.eqToHom_whiskerLeft_HEq _ _).trans hRight
  exact (eqToHom_comp_heq ..).trans ((comp_eqToHom_heq ..).trans hMiddle)

private theorem tensorator_whiskerR_whiskerL_heq {d : B}
    {f f' : a ⟶ b} (g : b ⟶ c) {h h' : c ⟶ d}
    (A : f ⟶ f') (T : h ⟶ h') :
    HEq (GrayCategory.tensorator (A ▷ₖ g) T).hom
      (GrayCategory.tensorator A (g ◁ₖ T)).hom := by
  rw [GrayCategory.tensorator_whiskerR_whiskerL]
  have hRight : HEq
      ((GrayCategory.tensorator A (g ◁ₖ T)).hom ▷
        eqToHom (Category.assoc f' g h').symm)
      (GrayCategory.tensorator A (g ◁ₖ T)).hom :=
    Bicategory.whiskerRight_eqToHom_HEq _ _
  have hMiddle : HEq
      (eqToHom (Category.assoc f g h) ◁
        ((GrayCategory.tensorator A (g ◁ₖ T)).hom ▷
          eqToHom (Category.assoc f' g h').symm))
      (GrayCategory.tensorator A (g ◁ₖ T)).hom :=
    (Bicategory.eqToHom_whiskerLeft_HEq _ _).trans hRight
  exact (eqToHom_comp_heq ..).trans ((comp_eqToHom_heq ..).trans hMiddle)

private theorem whiskerL₃_tensorator_heq {d : B}
    (f : a ⟶ b) {g g' : b ⟶ c} {h h' : c ⟶ d}
    (T : g ⟶ g') (D : h ⟶ h') :
    HEq (GrayCategory.tensorator (f ◁ₖ T) D).hom
      (f ◁₃ₖ (GrayCategory.tensorator T D).hom) := by
  rw [GrayCategory.whiskerL₃_tensorator]
  have hRight : HEq
      ((f ◁₃ₖ (GrayCategory.tensorator T D).hom) ▷
        eqToHom (Category.assoc f g' h').symm)
      (f ◁₃ₖ (GrayCategory.tensorator T D).hom) :=
    Bicategory.whiskerRight_eqToHom_HEq _ _
  have hMiddle : HEq
      (eqToHom (Category.assoc f g h) ◁
        ((f ◁₃ₖ (GrayCategory.tensorator T D).hom) ▷
          eqToHom (Category.assoc f g' h').symm))
      (f ◁₃ₖ (GrayCategory.tensorator T D).hom) :=
    (Bicategory.eqToHom_whiskerLeft_HEq _ _).trans hRight
  exact (eqToHom_comp_heq ..).trans ((comp_eqToHom_heq ..).trans hMiddle)

private theorem triCompMap₂_fst_heq
    {p₁ q₁ : a ⟶ b} {p₂ q₂ : b ⟶ c}
    {f₁ g₁ : p₁ ⟶ q₁} (A : f₁ ⟶ g₁) (f₂ : p₂ ⟶ q₂) :
    HEq ((compPseudofunctor a b c).map₂
        (Prod.mkHom A (𝟙 f₂) :
          (Prod.mkHom f₁ f₂ : (p₁, p₂) ⟶ (q₁, q₂)) ⟶
            (Prod.mkHom g₁ f₂ : (p₁, p₂) ⟶ (q₁, q₂))))
      ((A ▷₃ₖ p₂) ▷ (q₁ ◁ₖ f₂)) := by
  simp only [compPseudofunctor, GrayCategoryOps.whiskerL₃_id,
    whiskerLeft_id]
  exact heq_of_eq (Category.comp_id _)

private theorem triCompMap₂_snd_heq
    {p₁ q₁ : a ⟶ b} {p₂ q₂ : b ⟶ c}
    (f₁ : p₁ ⟶ q₁) {f₂ g₂ : p₂ ⟶ q₂} (A : f₂ ⟶ g₂) :
    HEq ((compPseudofunctor a b c).map₂
        (Prod.mkHom (𝟙 f₁) A :
          (Prod.mkHom f₁ f₂ : (p₁, p₂) ⟶ (q₁, q₂)) ⟶
            (Prod.mkHom f₁ g₂ : (p₁, p₂) ⟶ (q₁, q₂))))
      ((f₁ ▷ₖ p₂) ◁ (q₁ ◁₃ₖ A)) := by
  simp only [compPseudofunctor, GrayCategoryOps.whiskerR₃_id,
    id_whiskerRight]
  exact heq_of_eq (Category.id_comp _)

private theorem triAssocTensoratorExchange (a b c d : B)
    {X Y Z : TricategoryStruct.Hom₃ B a b c d}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    let sigma₁₂ := (GrayCategory.tensorator g.1 (f.2.1 ▷ₖ X.2.2)).hom;
    let sigma₂₃ := Z.1 ◁₃ₖ (GrayCategory.tensorator g.2.1 f.2.2).hom;
    let P₀ := (g.1 ▷ₖ (X.2.1 ≫ X.2.2)) ≫ (Z.1 ◁ₖ (f.2.1 ▷ₖ X.2.2));
    let P₁ := (Y.1 ◁ₖ (f.2.1 ▷ₖ X.2.2)) ≫ (g.1 ▷ₖ (Y.2.1 ≫ X.2.2));
    let Q₀ := Z.1 ◁ₖ ((g.2.1 ▷ₖ X.2.2) ≫ (Z.2.1 ◁ₖ f.2.2));
    let Q₁ := Z.1 ◁ₖ ((Y.2.1 ◁ₖ f.2.2) ≫ (g.2.1 ▷ₖ Y.2.2));
    let A := f.1 ▷ₖ (X.2.1 ≫ X.2.2);
    let F := Z.1 ◁ₖ (Z.2.1 ◁ₖ g.2.2);
    A ◁ (((P₀ ◁ sigma₂₃) ≫ (sigma₁₂ ▷ Q₁)) ▷ F) =
      A ◁ (((sigma₁₂ ▷ Q₀) ≫ (P₁ ◁ sigma₂₃)) ▷ F) := by
  dsimp only
  rw [Bicategory.whisker_exchange]

private theorem triAssocTensoratorExchangeCommon (a b c d : B)
    {X Y Z : TricategoryStruct.Hom₃ B a b c d}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    let sigma₁₂ := (GrayCategory.tensorator g.1 (f.2.1 ▷ₖ X.2.2)).hom;
    let sigma₂₃ := Z.1 ◁₃ₖ (GrayCategory.tensorator g.2.1 f.2.2).hom;
    let sigma₁₃ := (GrayCategory.tensorator g.1 (Y.2.1 ◁ₖ f.2.2)).hom;
    let P₀ := (g.1 ▷ₖ (X.2.1 ≫ X.2.2)) ≫ (Z.1 ◁ₖ (f.2.1 ▷ₖ X.2.2));
    let P₁ := (Y.1 ◁ₖ (f.2.1 ▷ₖ X.2.2)) ≫ (g.1 ▷ₖ (Y.2.1 ≫ X.2.2));
    let Q₀ := Z.1 ◁ₖ ((g.2.1 ▷ₖ X.2.2) ≫ (Z.2.1 ◁ₖ f.2.2));
    let Q₁ := Z.1 ◁ₖ ((Y.2.1 ◁ₖ f.2.2) ≫ (g.2.1 ▷ₖ Y.2.2));
    let A := f.1 ▷ₖ (X.2.1 ≫ X.2.2);
    let B₀ := Y.1 ◁ₖ (f.2.1 ▷ₖ X.2.2);
    let C₀ := g.1 ▷ₖ (Y.2.1 ≫ X.2.2);
    let D₀ := Z.1 ◁ₖ (Y.2.1 ◁ₖ f.2.2);
    let E₀ := Z.1 ◁ₖ (g.2.1 ▷ₖ Y.2.2);
    let F := Z.1 ◁ₖ (Z.2.1 ◁ₖ g.2.2);
    let L := A ◁ (((P₀ ◁ sigma₂₃) ≫ (sigma₁₂ ▷ Q₁)) ▷ F);
    let R := A ◁ (((sigma₁₂ ▷ Q₀) ≫ (P₁ ◁ sigma₂₃)) ▷ F);
    let m : A ≫ ((P₁ ≫ Q₁) ≫ F) =
        (A ≫ B₀) ≫ ((C₀ ≫ D₀) ≫ (E₀ ≫ F)) := by
      simp only [P₁, Q₁, B₀, C₀, D₀, E₀,
        GrayCategoryOps.whiskerL_comp₂, Bicategory.Strict.assoc]
    let T₁₃ := (A ≫ B₀) ◁ (sigma₁₃ ▷ (E₀ ≫ F));
    L ≫ eqToHom m ≫ T₁₃ = R ≫ eqToHom m ≫ T₁₃ := by
  dsimp only
  rw [triAssocTensoratorExchange]

private theorem triAssocMapCompMiddleLeft_eq (a b c d : B)
    {X Y Z : TricategoryStruct.Hom₃ B a b c d}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    ((f.1 ▷ₖ X.2.1) ≫
          (((Y.1 ◁ₖ f.2.1) ≫ (g.1 ▷ₖ Y.2.1)) ≫
            (Z.1 ◁ₖ g.2.1))) ▷ₖ X.2.2 ≫
        ((Z.1 ≫ Z.2.1) ◁ₖ (f.2.2 ≫ g.2.2)) =
      ((compPseudofunctor a b c).map (Prod.mkHom f.1 f.2.1) ▷ₖ X.2.2) ≫
        (((compPseudofunctor a b c).map (Prod.mkHom g.1 g.2.1) ▷ₖ X.2.2) ≫
          ((Z.1 ≫ Z.2.1) ◁ₖ f.2.2)) ≫
            ((Z.1 ≫ Z.2.1) ◁ₖ g.2.2) := by
  simp only [compPseudofunctor, whiskerR_comp₂, whiskerL_comp₂,
    Bicategory.Strict.assoc]

private theorem triAssocMapCompMiddleRight_eq (a b c d : B)
    {X Y Z : TricategoryStruct.Hom₃ B a b c d}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    ((f.1 ≫ g.1) ▷ₖ (X.2.1 ≫ X.2.2)) ≫
        (Z.1 ◁ₖ ((f.2.1 ▷ₖ X.2.2) ≫
          ((Y.2.1 ◁ₖ f.2.2) ≫ (g.2.1 ▷ₖ Y.2.2)) ≫
            (Z.2.1 ◁ₖ g.2.2))) =
      (f.1 ▷ₖ (X.2.1 ≫ X.2.2)) ≫
        ((g.1 ▷ₖ (X.2.1 ≫ X.2.2)) ≫
          (Z.1 ◁ₖ (compPseudofunctor b c d).map f.2)) ≫
            (Z.1 ◁ₖ (compPseudofunctor b c d).map g.2) := by
  simp only [compPseudofunctor, whiskerR_comp₂, whiskerL_comp₂,
    Bicategory.Strict.assoc]

private theorem triAssocMapCompTail_heq (a b c d : B)
    {X Y Z : TricategoryStruct.Hom₃ B a b c d}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    HEq (((Z.1 ◁ₖ g.2.1) ▷ₖ X.2.2) ≫
        ((Z.1 ≫ Z.2.1) ◁ₖ (f.2.2 ≫ g.2.2)))
      ((Z.1 ◁ₖ ((g.2.1 ▷ₖ X.2.2) ≫ (Z.2.1 ◁ₖ f.2.2))) ≫
        (Z.1 ◁ₖ (Z.2.1 ◁ₖ g.2.2))) := by
  have h := gray_assocTail_heq Z.1 g.2.1 (f.2.2 ≫ g.2.2)
  have e : Z.1 ◁ₖ ((g.2.1 ▷ₖ X.2.2) ≫
      (Z.2.1 ◁ₖ (f.2.2 ≫ g.2.2))) =
      (Z.1 ◁ₖ ((g.2.1 ▷ₖ X.2.2) ≫ (Z.2.1 ◁ₖ f.2.2))) ≫
        (Z.1 ◁ₖ (Z.2.1 ◁ₖ g.2.2)) := by
    simp only [GrayCategoryOps.whiskerL_comp₂, Bicategory.Strict.assoc]
  exact h.trans (heq_of_eq e)

private theorem triAssocMapCompFirstLeft_heq (a b c d : B)
    {X Y Z : TricategoryStruct.Hom₃ B a b c d}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    HEq (((((f.1 ▷ₖ X.2.1) ◁
        ((GrayCategory.tensorator g.1 f.2.1).hom ▷ (Z.1 ◁ₖ g.2.1))) ▷₃ₖ X.2.2) ▷
          ((Z.1 ≫ Z.2.1) ◁ₖ (f.2.2 ≫ g.2.2))))
      ((f.1 ▷ₖ (X.2.1 ≫ X.2.2)) ◁
        (((GrayCategory.tensorator g.1 (f.2.1 ▷ₖ X.2.2)).hom ▷
          (Z.1 ◁ₖ ((g.2.1 ▷ₖ X.2.2) ≫ (Z.2.1 ◁ₖ f.2.2)))) ▷
            (Z.1 ◁ₖ (Z.2.1 ◁ₖ g.2.2)))) := by
  let s := (GrayCategory.tensorator g.1 f.2.1).hom
  let t := Z.1 ◁ₖ g.2.1
  let k := (Z.1 ≫ Z.2.1) ◁ₖ (f.2.2 ≫ g.2.2)
  let p := (f.1 ▷ₖ X.2.1) ▷ₖ X.2.2
  have h₀ := whiskerR₃_whiskerLeft_heq (f.1 ▷ₖ X.2.1) (s ▷ t) X.2.2
  have h₀' : HEq
      (((((f.1 ▷ₖ X.2.1) ◁ (s ▷ t)) ▷₃ₖ X.2.2) ▷ k))
      ((p ◁ ((s ▷ t) ▷₃ₖ X.2.2)) ▷ k) := by
    exact heq_whiskerRight_full (D := (a ⟶ d)) rfl rfl rfl
      (heq_of_eq (GrayCategoryOps.whiskerR_comp₂ (f.1 ▷ₖ X.2.1)
        (((g.1 ▷ₖ X.2.1) ≫ (Z.1 ◁ₖ f.2.1)) ≫ t) X.2.2))
      (heq_of_eq (GrayCategoryOps.whiskerR_comp₂ (f.1 ▷ₖ X.2.1)
        (((Y.1 ◁ₖ f.2.1) ≫ (g.1 ▷ₖ Y.2.1)) ≫ t) X.2.2))
      HEq.rfl h₀
  have h₁ := whiskerR₃_whiskerRight_heq s t X.2.2
  have e₁s := GrayCategoryOps.whiskerR_comp₂
    (((g.1 ▷ₖ X.2.1) ≫ (Z.1 ◁ₖ f.2.1))) t X.2.2
  have e₁t := GrayCategoryOps.whiskerR_comp₂
    (((Y.1 ◁ₖ f.2.1) ≫ (g.1 ▷ₖ Y.2.1))) t X.2.2
  have h₁L : HEq (p ◁ ((s ▷ t) ▷₃ₖ X.2.2))
      (p ◁ ((s ▷₃ₖ X.2.2) ▷ (t ▷ₖ X.2.2))) :=
    heq_whiskerLeft_full (D := (a ⟶ d)) rfl rfl rfl HEq.rfl
      (heq_of_eq e₁s) (heq_of_eq e₁t) h₁
  have h₁' : HEq ((p ◁ ((s ▷ t) ▷₃ₖ X.2.2)) ▷ k)
      ((p ◁ ((s ▷₃ₖ X.2.2) ▷ (t ▷ₖ X.2.2))) ▷ k) :=
    heq_whiskerRight_full (D := (a ⟶ d)) rfl rfl rfl
      (heq_of_eq (congrArg (fun T => p ≫ T) e₁s))
      (heq_of_eq (congrArg (fun T => p ≫ T) e₁t)) HEq.rfl h₁L
  have h₂ := whisker_assoc_heq p ((s ▷₃ₖ X.2.2) ▷ (t ▷ₖ X.2.2)) k
  have h₃ := (whiskerRight_comp_heq (s ▷₃ₖ X.2.2) (t ▷ₖ X.2.2) k).symm
  have h₃L : HEq
      (p ◁ (((s ▷₃ₖ X.2.2) ▷ (t ▷ₖ X.2.2)) ▷ k))
      (p ◁ ((s ▷₃ₖ X.2.2) ▷ ((t ▷ₖ X.2.2) ≫ k))) :=
    heq_whiskerLeft_full (D := (a ⟶ d)) rfl rfl rfl HEq.rfl
      (heq_of_eq (Category.assoc _ _ _)) (heq_of_eq (Category.assoc _ _ _)) h₃
  have hs := tensorator_whiskerR₃_heq g.1 f.2.1 X.2.2
  have hsSrc := (conj_eqToHom_iff_heq _ _
    (Category.assoc Y.1 X.2.1 X.2.2) (Category.assoc Z.1 Y.2.1 X.2.2)).1
      (GrayCategoryOps.tensoratorSrc_whiskerR g.1 f.2.1 X.2.2)
  have hsTgt := (conj_eqToHom_iff_heq _ _
    (Category.assoc Y.1 X.2.1 X.2.2) (Category.assoc Z.1 Y.2.1 X.2.2)).1
      (GrayCategoryOps.tensoratorTgt_whiskerR g.1 f.2.1 X.2.2)
  have ht := triAssocMapCompTail_heq a b c d f g
  have hst := heq_whiskerRight_full (D := (a ⟶ d))
    (Category.assoc Y.1 X.2.1 X.2.2) (Category.assoc Z.1 Y.2.1 X.2.2)
    (Category.assoc Z.1 Z.2.1 Z.2.2) hsSrc hsTgt ht hs
  have hp := (gray_whiskerR_comp_heq f.1 X.2.1 X.2.2).symm
  have hSrc := Bicategory.heq_bicat_comp (H := (a ⟶ d))
    (Category.assoc Y.1 X.2.1 X.2.2) (Category.assoc Z.1 Y.2.1 X.2.2)
    (Category.assoc Z.1 Z.2.1 Z.2.2) (hf := hsSrc) (hg := ht)
  have hTgt := Bicategory.heq_bicat_comp (H := (a ⟶ d))
    (Category.assoc Y.1 X.2.1 X.2.2) (Category.assoc Z.1 Y.2.1 X.2.2)
    (Category.assoc Z.1 Z.2.1 Z.2.2) (hf := hsTgt) (hg := ht)
  have h₄ := heq_whiskerLeft_full (D := (a ⟶ d))
    (Category.assoc X.1 X.2.1 X.2.2) (Category.assoc Y.1 X.2.1 X.2.2)
    (Category.assoc Z.1 Z.2.1 Z.2.2) hp hSrc hTgt hst
  have h₅ := whiskerRight_comp_heq
    (GrayCategory.tensorator g.1 (f.2.1 ▷ₖ X.2.2)).hom
    (Z.1 ◁ₖ ((g.2.1 ▷ₖ X.2.2) ≫ (Z.2.1 ◁ₖ f.2.2)))
    (Z.1 ◁ₖ (Z.2.1 ◁ₖ g.2.2))
  have h₅L := heq_whiskerLeft_full (D := (a ⟶ d))
    (f := f.1 ▷ₖ (X.2.1 ≫ X.2.2)) (f' := f.1 ▷ₖ (X.2.1 ≫ X.2.2))
    rfl rfl rfl HEq.rfl
    (heq_of_eq (Category.assoc
      ((g.1 ▷ₖ (X.2.1 ≫ X.2.2)) ≫ (Z.1 ◁ₖ (f.2.1 ▷ₖ X.2.2)))
      (Z.1 ◁ₖ ((g.2.1 ▷ₖ X.2.2) ≫ (Z.2.1 ◁ₖ f.2.2)))
      (Z.1 ◁ₖ (Z.2.1 ◁ₖ g.2.2))).symm)
    (heq_of_eq (Category.assoc
      ((Y.1 ◁ₖ (f.2.1 ▷ₖ X.2.2)) ≫ (g.1 ▷ₖ (Y.2.1 ≫ X.2.2)))
      (Z.1 ◁ₖ ((g.2.1 ▷ₖ X.2.2) ≫ (Z.2.1 ◁ₖ f.2.2)))
      (Z.1 ◁ₖ (Z.2.1 ◁ₖ g.2.2))).symm) h₅
  exact h₀'.trans (h₁'.trans (h₂.trans (h₃L.trans (h₄.trans h₅L))))

private theorem triAssocMapCompFirstRight_heq (a b c d : B)
    {X Y Z : TricategoryStruct.Hom₃ B a b c d}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    HEq (((f.1 ≫ g.1) ▷ₖ (X.2.1 ≫ X.2.2)) ◁
        (Z.1 ◁₃ₖ ((f.2.1 ▷ₖ X.2.2) ◁
          ((GrayCategory.tensorator g.2.1 f.2.2).hom ▷ (Z.2.1 ◁ₖ g.2.2)))))
      ((f.1 ▷ₖ (X.2.1 ≫ X.2.2)) ◁
        ((((g.1 ▷ₖ (X.2.1 ≫ X.2.2)) ≫ (Z.1 ◁ₖ (f.2.1 ▷ₖ X.2.2))) ◁
          (Z.1 ◁₃ₖ (GrayCategory.tensorator g.2.1 f.2.2).hom)) ▷
            (Z.1 ◁ₖ (Z.2.1 ◁ₖ g.2.2)))) := by
  let p := (f.1 ≫ g.1) ▷ₖ (X.2.1 ≫ X.2.2)
  let u := f.2.1 ▷ₖ X.2.2
  let s := (GrayCategory.tensorator g.2.1 f.2.2).hom
  let t := Z.2.1 ◁ₖ g.2.2
  let zu := Z.1 ◁ₖ u
  let zs := Z.1 ◁₃ₖ s
  let zt := Z.1 ◁ₖ t
  let A := f.1 ▷ₖ (X.2.1 ≫ X.2.2)
  let G := g.1 ▷ₖ (X.2.1 ≫ X.2.2)
  have h₀ := whiskerL₃_whiskerLeft_heq Z.1 u (s ▷ t)
  have e₀s := GrayCategoryOps.whiskerL_comp₂ Z.1 u
    (((g.2.1 ▷ₖ X.2.2) ≫ (Z.2.1 ◁ₖ f.2.2)) ≫ t)
  have e₀t := GrayCategoryOps.whiskerL_comp₂ Z.1 u
    (((Y.2.1 ◁ₖ f.2.2) ≫ (g.2.1 ▷ₖ Y.2.2)) ≫ t)
  have h₀' : HEq (p ◁ (Z.1 ◁₃ₖ (u ◁ (s ▷ t))))
      (p ◁ (zu ◁ (Z.1 ◁₃ₖ (s ▷ t)))) :=
    heq_whiskerLeft_full (D := (a ⟶ d)) (f := p) (f' := p)
      rfl rfl rfl HEq.rfl
      (heq_of_eq e₀s) (heq_of_eq e₀t) h₀
  have h₁ := whiskerL₃_whiskerRight_heq Z.1 s t
  have e₁s := GrayCategoryOps.whiskerL_comp₂ Z.1
    (((g.2.1 ▷ₖ X.2.2) ≫ (Z.2.1 ◁ₖ f.2.2))) t
  have e₁t := GrayCategoryOps.whiskerL_comp₂ Z.1
    (((Y.2.1 ◁ₖ f.2.2) ≫ (g.2.1 ▷ₖ Y.2.2))) t
  have h₁u : HEq (zu ◁ (Z.1 ◁₃ₖ (s ▷ t)))
      (zu ◁ (zs ▷ zt)) :=
    heq_whiskerLeft_full (D := (a ⟶ d)) (f := zu) (f' := zu)
      rfl rfl rfl HEq.rfl
      (heq_of_eq e₁s) (heq_of_eq e₁t) h₁
  have h₁' : HEq (p ◁ (zu ◁ (Z.1 ◁₃ₖ (s ▷ t))))
      (p ◁ (zu ◁ (zs ▷ zt))) :=
    heq_whiskerLeft_full (D := (a ⟶ d)) (f := p) (f' := p)
      rfl rfl rfl HEq.rfl
      (heq_of_eq (congrArg (fun T => zu ≫ T) e₁s))
      (heq_of_eq (congrArg (fun T => zu ≫ T) e₁t)) h₁u
  have h₂ := (comp_whiskerLeft_heq p zu (zs ▷ zt)).symm
  have hp : HEq p (A ≫ G) := heq_of_eq (GrayCategoryOps.whiskerR_comp₂ f.1 g.1
    (X.2.1 ≫ X.2.2))
  have hpzu := Bicategory.heq_bicat_comp (H := (a ⟶ d))
    (f := p) (f' := A ≫ G) (g := zu) (g' := zu)
    rfl rfl rfl hp HEq.rfl
  have h₃ := heq_whiskerLeft_full (D := (a ⟶ d))
    (f := p ≫ zu) (f' := (A ≫ G) ≫ zu) rfl rfl rfl hpzu
    HEq.rfl HEq.rfl (HEq.rfl : HEq (zs ▷ zt) (zs ▷ zt))
  have h₄a := comp_whiskerLeft_heq (A ≫ G) zu (zs ▷ zt)
  have h₄b := comp_whiskerLeft_heq A G (zu ◁ (zs ▷ zt))
  have h₄cCore := (comp_whiskerLeft_heq G zu (zs ▷ zt)).symm
  have h₄c := heq_whiskerLeft_full (D := (a ⟶ d))
    (f := A) (f' := A)
    (g := G ≫ (zu ≫ ((Z.1 ◁ₖ ((g.2.1 ▷ₖ X.2.2) ≫
      (Z.2.1 ◁ₖ f.2.2))) ≫ zt)))
    (g' := (G ≫ zu) ≫ ((Z.1 ◁ₖ ((g.2.1 ▷ₖ X.2.2) ≫
      (Z.2.1 ◁ₖ f.2.2))) ≫ zt))
    (h := G ≫ (zu ≫ ((Z.1 ◁ₖ ((Y.2.1 ◁ₖ f.2.2) ≫
      (g.2.1 ▷ₖ Y.2.2))) ≫ zt)))
    (h' := (G ≫ zu) ≫ ((Z.1 ◁ₖ ((Y.2.1 ◁ₖ f.2.2) ≫
      (g.2.1 ▷ₖ Y.2.2))) ≫ zt))
    rfl rfl rfl HEq.rfl
    (heq_of_eq (Category.assoc _ _ _).symm)
    (heq_of_eq (Category.assoc _ _ _).symm) h₄cCore
  have hAssoc := (whisker_assoc_heq (G ≫ zu) zs zt).symm
  have h₅ := heq_whiskerLeft_full (D := (a ⟶ d))
    (f := A) (f' := A) rfl rfl rfl HEq.rfl
    (heq_of_eq (Category.assoc _ _ _).symm) (heq_of_eq (Category.assoc _ _ _).symm) hAssoc
  exact h₀'.trans (h₁'.trans (h₂.trans (h₃.trans
    (h₄a.trans (h₄b.trans (h₄c.trans h₅))))))

private theorem outerLeftFirstPacket_eq (a b c d : B)
    {X Y Z : TricategoryStruct.Hom₃ B a b c d}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    let eta := g.1 ▷ₖ Y.2.1;
    let eta' := Z.1 ◁ₖ g.2.1;
    let theta := f.2.2;
    let tail := (Z.1 ≫ Z.2.1) ◁ₖ theta;
    let c₀ := eqToHom (GrayCategoryOps.whiskerR_comp₂ eta eta' X.2.2) ▷ tail;
    let c₁ := (eta ▷ₖ X.2.2) ◁ (GrayCategory.tensorator eta' theta).hom;
    c₀ ⊗≫ c₁ =
      c₀ ≫ (α_ (eta ▷ₖ X.2.2) (eta' ▷ₖ X.2.2) tail).hom ≫ c₁ := by
  dsimp only
  change _ ≫ (bicategoricalIso _ _).hom ≫ _ = _
  simp only [BicategoricalCoherence.assoc_iso, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.whiskerRight_iso,
    Iso.trans_hom, Iso.refl_hom,
    Bicategory.Strict.associator_eqToIso,
    eqToIso.hom,
    whiskerRightIso_hom, id_whiskerRight,
    Category.comp_id]

private theorem outerLeftSecondPacket_eq (a b c d : B)
    {X Y Z : TricategoryStruct.Hom₃ B a b c d}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    let eta := g.1 ▷ₖ Y.2.1;
    let eta' := Z.1 ◁ₖ g.2.1;
    let theta := f.2.2;
    let c₁ := (eta ▷ₖ X.2.2) ◁ (GrayCategory.tensorator eta' theta).hom;
    let c₂ := (GrayCategory.tensorator eta theta).hom ▷ (eta' ▷ₖ Y.2.2);
    c₁ ⊗≫ c₂ =
      c₁ ≫ (α_ (eta ▷ₖ X.2.2) ((Z.1 ≫ Y.2.1) ◁ₖ theta)
        (eta' ▷ₖ Y.2.2)).inv ≫ c₂ := by
  dsimp only
  change _ ≫ (bicategoricalIso _ _).hom ≫ _ = _
  simp only [BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    Bicategory.Strict.associator_eqToIso,
    eqToIso.inv,
    whiskerRightIso_hom, id_whiskerRight,
    Category.id_comp]

private theorem outerLeftThirdPacket_eq (a b c d : B)
    {X Y Z : TricategoryStruct.Hom₃ B a b c d}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    let eta := g.1 ▷ₖ Y.2.1;
    let eta' := Z.1 ◁ₖ g.2.1;
    let theta := f.2.2;
    let c₂ := (GrayCategory.tensorator eta theta).hom ▷ (eta' ▷ₖ Y.2.2);
    let c₃ := ((Y.1 ≫ Y.2.1) ◁ₖ theta) ◁
      eqToHom (GrayCategoryOps.whiskerR_comp₂ eta eta' Y.2.2).symm;
    c₂ ⊗≫ c₃ =
      c₂ ≫ (α_ ((Y.1 ≫ Y.2.1) ◁ₖ theta)
        (eta ▷ₖ Y.2.2) (eta' ▷ₖ Y.2.2)).hom ≫ c₃ := by
  dsimp only
  change _ ≫ (bicategoricalIso _ _).hom ≫ _ = _
  simp only [BicategoricalCoherence.assoc_iso, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.whiskerRight_iso,
    Iso.trans_hom, Iso.refl_hom,
    Bicategory.Strict.associator_eqToIso,
    eqToIso.hom,
    whiskerRightIso_hom, id_whiskerRight,
    Category.comp_id]

private theorem outerLeftFullPacket_eq (a b c d : B)
    {X Y Z : TricategoryStruct.Hom₃ B a b c d}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    let eta := g.1 ▷ₖ Y.2.1;
    let eta' := Z.1 ◁ₖ g.2.1;
    let theta := f.2.2;
    let tail := (Z.1 ≫ Z.2.1) ◁ₖ theta;
    let c₀ := eqToHom (GrayCategoryOps.whiskerR_comp₂ eta eta' X.2.2) ▷ tail;
    let c₁ := (eta ▷ₖ X.2.2) ◁ (GrayCategory.tensorator eta' theta).hom;
    let c₂ := (GrayCategory.tensorator eta theta).hom ▷ (eta' ▷ₖ Y.2.2);
    let c₃ := ((Y.1 ≫ Y.2.1) ◁ₖ theta) ◁
      eqToHom (GrayCategoryOps.whiskerR_comp₂ eta eta' Y.2.2).symm;
    c₀ ⊗≫ c₁ ⊗≫ c₂ ⊗≫ c₃ =
      c₀ ≫ (α_ (eta ▷ₖ X.2.2) (eta' ▷ₖ X.2.2) tail).hom ≫ c₁ ≫
        (α_ (eta ▷ₖ X.2.2) ((Z.1 ≫ Y.2.1) ◁ₖ theta)
          (eta' ▷ₖ Y.2.2)).inv ≫ c₂ ≫
        (α_ ((Y.1 ≫ Y.2.1) ◁ₖ theta) (eta ▷ₖ Y.2.2)
          (eta' ▷ₖ Y.2.2)).hom ≫ c₃ := by
  dsimp only
  simp only [bicategoricalComp, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.assoc'_iso,
    Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    Bicategory.Strict.associator_eqToIso,
    eqToIso.hom, eqToIso.inv,
    whiskerRightIso_hom, id_whiskerRight,
    Category.id_comp, Category.comp_id]

private theorem outerLeftFullPacket_entry_eq (a b c d : B)
    {X Y Z : TricategoryStruct.Hom₃ B a b c d}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    let eta := g.1 ▷ₖ Y.2.1;
    let eta' := Z.1 ◁ₖ g.2.1;
    let theta := f.2.2;
    let tail := (Z.1 ≫ Z.2.1) ◁ₖ theta;
    let entry : ((eta ≫ eta') ▷ₖ X.2.2) ≫ tail =
        (eta ▷ₖ X.2.2) ≫ ((eta' ▷ₖ X.2.2) ≫ tail) := by
      rw [GrayCategoryOps.whiskerR_comp₂]
      exact Bicategory.Strict.assoc _ _ _;
    let c₀ := eqToHom (GrayCategoryOps.whiskerR_comp₂ eta eta' X.2.2) ▷ tail;
    let c₁ := (eta ▷ₖ X.2.2) ◁ (GrayCategory.tensorator eta' theta).hom;
    let c₂ := (GrayCategory.tensorator eta theta).hom ▷ (eta' ▷ₖ Y.2.2);
    let c₃ := ((Y.1 ≫ Y.2.1) ◁ₖ theta) ◁
      eqToHom (GrayCategoryOps.whiskerR_comp₂ eta eta' Y.2.2).symm;
    c₀ ⊗≫ c₁ ⊗≫ c₂ ⊗≫ c₃ =
      eqToHom entry ≫ c₁ ≫
        (α_ (eta ▷ₖ X.2.2) ((Z.1 ≫ Y.2.1) ◁ₖ theta)
          (eta' ▷ₖ Y.2.2)).inv ≫ c₂ ≫
        (α_ ((Y.1 ≫ Y.2.1) ◁ₖ theta) (eta ▷ₖ Y.2.2)
          (eta' ▷ₖ Y.2.2)).hom ≫ c₃ := by
  dsimp only
  rw [outerLeftFullPacket_eq a b c d f g]
  simp only [Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    Bicategory.eqToHom_whiskerRight, Bicategory.whiskerLeft_eqToHom,
    ← Category.assoc, eqToHom_trans]

private theorem outerLeftFirstTensorator_heq (a b c d : B)
    {X Y Z : TricategoryStruct.Hom₃ B a b c d}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    HEq ((((g.1 ▷ₖ Y.2.1) ▷ₖ X.2.2) ◁
        (GrayCategory.tensorator (Z.1 ◁ₖ g.2.1) f.2.2).hom))
      ((g.1 ▷ₖ (Y.2.1 ≫ X.2.2)) ◁
        (Z.1 ◁₃ₖ (GrayCategory.tensorator g.2.1 f.2.2).hom)) := by
  have hSrc := (conj_eqToHom_iff_heq _ _
    (Category.assoc Z.1 Y.2.1 X.2.2)
    (Category.assoc Z.1 Z.2.1 Y.2.2)).1
      (GrayCategoryOps.tensoratorSrc_whiskerL Z.1 g.2.1 f.2.2)
  have hTgt := (conj_eqToHom_iff_heq _ _
    (Category.assoc Z.1 Y.2.1 X.2.2)
    (Category.assoc Z.1 Z.2.1 Y.2.2)).1
      (GrayCategoryOps.tensoratorTgt_whiskerL Z.1 g.2.1 f.2.2)
  exact heq_whiskerLeft_full (D := (a ⟶ d))
    (Category.assoc Y.1 Y.2.1 X.2.2)
    (Category.assoc Z.1 Y.2.1 X.2.2)
    (Category.assoc Z.1 Z.2.1 Y.2.2)
    (gray_whiskerR_comp_heq g.1 Y.2.1 X.2.2).symm hSrc hTgt
    (whiskerL₃_tensorator_heq Z.1 g.2.1 f.2.2)

private theorem outerLeftSecondTensorator_heq (a b c d : B)
    {X Y Z : TricategoryStruct.Hom₃ B a b c d}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    HEq ((GrayCategory.tensorator (g.1 ▷ₖ Y.2.1) f.2.2).hom ▷
        ((Z.1 ◁ₖ g.2.1) ▷ₖ Y.2.2))
      ((GrayCategory.tensorator g.1 (Y.2.1 ◁ₖ f.2.2)).hom ▷
        (Z.1 ◁ₖ (g.2.1 ▷ₖ Y.2.2))) := by
  have hSrc := (conj_eqToHom_iff_heq _ _
    (Category.assoc Y.1 Y.2.1 X.2.2)
    (Category.assoc Z.1 Y.2.1 Y.2.2)).1
      (GrayCategoryOps.tensoratorSrc_whiskerR_whiskerL Y.2.1 g.1 f.2.2)
  have hTgt := (conj_eqToHom_iff_heq _ _
    (Category.assoc Y.1 Y.2.1 X.2.2)
    (Category.assoc Z.1 Y.2.1 Y.2.2)).1
      (GrayCategoryOps.tensoratorTgt_whiskerR_whiskerL Y.2.1 g.1 f.2.2)
  exact heq_whiskerRight_full (D := (a ⟶ d))
    (Category.assoc Y.1 Y.2.1 X.2.2)
    (Category.assoc Z.1 Y.2.1 Y.2.2)
    (Category.assoc Z.1 Z.2.1 Y.2.2)
    hSrc hTgt (gray_whiskerL_whiskerR_heq Z.1 g.2.1 Y.2.2)
    (tensorator_whiskerR_whiskerL_heq Y.2.1 g.1 f.2.2)

private theorem outerLeftTensorator_heq (a b c d : B)
    {X Y Z : TricategoryStruct.Hom₃ B a b c d}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    let C := g.1 ▷ₖ (Y.2.1 ≫ X.2.2);
    let D := Z.1 ◁ₖ (Y.2.1 ◁ₖ f.2.2);
    let E := Z.1 ◁ₖ (g.2.1 ▷ₖ Y.2.2);
    let Q₁ := Z.1 ◁ₖ ((Y.2.1 ◁ₖ f.2.2) ≫ (g.2.1 ▷ₖ Y.2.2));
    let middle : C ≫ Q₁ = (C ≫ D) ≫ E := by
      simp only [Q₁, D, E, GrayCategoryOps.whiskerL_comp₂, Bicategory.Strict.assoc];
    HEq (GrayCategory.tensorator
        ((g.1 ▷ₖ Y.2.1) ≫ (Z.1 ◁ₖ g.2.1)) f.2.2).hom
      ((C ◁ (Z.1 ◁₃ₖ (GrayCategory.tensorator g.2.1 f.2.2).hom)) ≫
        eqToHom middle ≫
          ((GrayCategory.tensorator g.1 (Y.2.1 ◁ₖ f.2.2)).hom ▷ E)) := by
  let eta := g.1 ▷ₖ Y.2.1
  let eta' := Z.1 ◁ₖ g.2.1
  let theta := f.2.2
  let tail := (Z.1 ≫ Z.2.1) ◁ₖ theta
  let C := g.1 ▷ₖ (Y.2.1 ≫ X.2.2)
  let D := Z.1 ◁ₖ (Y.2.1 ◁ₖ theta)
  let E := Z.1 ◁ₖ (g.2.1 ▷ₖ Y.2.2)
  let D' := Y.1 ◁ₖ (Y.2.1 ◁ₖ theta)
  let C' := g.1 ▷ₖ (Y.2.1 ≫ Y.2.2)
  let Q₀ := Z.1 ◁ₖ ((g.2.1 ▷ₖ X.2.2) ≫ (Z.2.1 ◁ₖ theta))
  let Q₁ := Z.1 ◁ₖ ((Y.2.1 ◁ₖ theta) ≫ (g.2.1 ▷ₖ Y.2.2))
  let middle : C ≫ Q₁ = (C ≫ D) ≫ E := by
    simp only [Q₁, D, E, GrayCategoryOps.whiskerL_comp₂, Bicategory.Strict.assoc]
  let entry : ((eta ≫ eta') ▷ₖ X.2.2) ≫ tail =
      (eta ▷ₖ X.2.2) ≫ ((eta' ▷ₖ X.2.2) ≫ tail) := by
    rw [GrayCategoryOps.whiskerR_comp₂]
    exact Bicategory.Strict.assoc _ _ _
  let exit : ((((Y.1 ≫ Y.2.1) ◁ₖ theta) ≫ (eta ▷ₖ Y.2.2)) ≫
      (eta' ▷ₖ Y.2.2)) =
      ((Y.1 ≫ Y.2.1) ◁ₖ theta) ≫ ((eta ≫ eta') ▷ₖ Y.2.2) := by
    rw [GrayCategoryOps.whiskerR_comp₂]
    exact Bicategory.Strict.assoc _ _ _
  let c₁ := (eta ▷ₖ X.2.2) ◁ (GrayCategory.tensorator eta' theta).hom
  let c₂ := (GrayCategory.tensorator eta theta).hom ▷ (eta' ▷ₖ Y.2.2)
  let rawMiddle := (α_ (eta ▷ₖ X.2.2) ((Z.1 ≫ Y.2.1) ◁ₖ theta)
    (eta' ▷ₖ Y.2.2)).inv
  let T₂₃ := C ◁ (Z.1 ◁₃ₖ (GrayCategory.tensorator g.2.1 theta).hom)
  let T₁₃ := (GrayCategory.tensorator g.1 (Y.2.1 ◁ₖ theta)).hom ▷ E
  change HEq (GrayCategory.tensorator (eta ≫ eta') theta).hom
    (T₂₃ ≫ eqToHom middle ≫ T₁₃)
  have hProduction : (GrayCategory.tensorator (eta ≫ eta') theta).hom =
      eqToHom entry ≫ c₁ ≫ rawMiddle ≫ c₂ ≫ eqToHom exit := by
    rw [GrayCategory.tensorator_comp_left]
    simpa only [eta, eta', theta, tail, c₁, c₂, rawMiddle, entry, exit,
      Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
      Bicategory.whiskerLeft_eqToHom, ← Category.assoc, eqToHom_trans] using
      outerLeftFullPacket_entry_eq a b c d f g
  have hC := (gray_whiskerR_comp_heq g.1 Y.2.1 X.2.2).symm
  have hQ₀ := (conj_eqToHom_iff_heq _ _
    (Category.assoc Z.1 Y.2.1 X.2.2)
    (Category.assoc Z.1 Z.2.1 Y.2.2)).1
      (GrayCategoryOps.tensoratorSrc_whiskerL Z.1 g.2.1 theta)
  have hQ₁ := (conj_eqToHom_iff_heq _ _
    (Category.assoc Z.1 Y.2.1 X.2.2)
    (Category.assoc Z.1 Z.2.1 Y.2.2)).1
      (GrayCategoryOps.tensoratorTgt_whiskerL Z.1 g.2.1 theta)
  have h₁ : HEq ((eta ▷ₖ X.2.2) ≫ ((eta' ▷ₖ X.2.2) ≫ tail)) (C ≫ Q₀) :=
    Bicategory.heq_bicat_comp (H := (a ⟶ d))
      (Category.assoc Y.1 Y.2.1 X.2.2)
      (Category.assoc Z.1 Y.2.1 X.2.2)
      (Category.assoc Z.1 Z.2.1 Y.2.2) hC hQ₀
  have h₂ : HEq ((eta ▷ₖ X.2.2) ≫
      (((Z.1 ≫ Y.2.1) ◁ₖ theta) ≫ (eta' ▷ₖ Y.2.2))) (C ≫ Q₁) :=
    Bicategory.heq_bicat_comp (H := (a ⟶ d))
      (Category.assoc Y.1 Y.2.1 X.2.2)
      (Category.assoc Z.1 Y.2.1 X.2.2)
      (Category.assoc Z.1 Z.2.1 Y.2.2) hC hQ₁
  have hSigmaSrc := (conj_eqToHom_iff_heq _ _
    (Category.assoc Y.1 Y.2.1 X.2.2)
    (Category.assoc Z.1 Y.2.1 Y.2.2)).1
      (GrayCategoryOps.tensoratorSrc_whiskerR_whiskerL Y.2.1 g.1 theta)
  have hSigmaTgt := (conj_eqToHom_iff_heq _ _
    (Category.assoc Y.1 Y.2.1 X.2.2)
    (Category.assoc Z.1 Y.2.1 Y.2.2)).1
      (GrayCategoryOps.tensoratorTgt_whiskerR_whiskerL Y.2.1 g.1 theta)
  have hE := gray_whiskerL_whiskerR_heq Z.1 g.2.1 Y.2.2
  have h₃ : HEq (((eta ▷ₖ X.2.2) ≫ ((Z.1 ≫ Y.2.1) ◁ₖ theta)) ≫
      (eta' ▷ₖ Y.2.2)) ((C ≫ D) ≫ E) :=
    Bicategory.heq_bicat_comp (H := (a ⟶ d))
      (Category.assoc Y.1 Y.2.1 X.2.2)
      (Category.assoc Z.1 Y.2.1 Y.2.2)
      (Category.assoc Z.1 Z.2.1 Y.2.2) hSigmaSrc hE
  have h₄ : HEq ((((Y.1 ≫ Y.2.1) ◁ₖ theta) ≫ (eta ▷ₖ Y.2.2)) ≫
      (eta' ▷ₖ Y.2.2)) ((D' ≫ C') ≫ E) :=
    Bicategory.heq_bicat_comp (H := (a ⟶ d))
      (Category.assoc Y.1 Y.2.1 X.2.2)
      (Category.assoc Z.1 Y.2.1 Y.2.2)
      (Category.assoc Z.1 Z.2.1 Y.2.2) hSigmaTgt hE
  have h₀ : HEq (((eta ≫ eta') ▷ₖ X.2.2) ≫ tail) (C ≫ Q₀) :=
    (heq_of_eq entry).trans h₁
  have h₅ : HEq (((Y.1 ≫ Y.2.1) ◁ₖ theta) ≫ ((eta ≫ eta') ▷ₖ Y.2.2))
      ((D' ≫ C') ≫ E) :=
    (heq_of_eq exit).symm.trans h₄
  have hEntry : HEq (eqToHom entry) (𝟙 (C ≫ Q₀)) :=
    (eqToHom_heq_id_cod _ _ entry).trans
      (id₂_heq_full (D := (a ⟶ d))
        (Category.assoc Y.1 Y.2.1 X.2.2)
        (Category.assoc Z.1 Z.2.1 Y.2.2) h₁)
  have hMiddleId : HEq rawMiddle (𝟙 (C ≫ Q₁)) := by
    simp only [rawMiddle, Bicategory.Strict.associator_eqToIso, eqToIso.inv]
    exact (eqToHom_heq_id_dom _ _ _).trans
      (id₂_heq_full (D := (a ⟶ d))
        (Category.assoc Y.1 Y.2.1 X.2.2)
        (Category.assoc Z.1 Z.2.1 Y.2.2) h₂)
  have hMiddle : HEq rawMiddle (eqToHom middle) :=
    hMiddleId.trans (eqToHom_heq_id_dom _ _ middle).symm
  have hExit : HEq (eqToHom exit) (𝟙 ((D' ≫ C') ≫ E)) :=
    (eqToHom_heq_id_dom _ _ exit).trans
      (id₂_heq_full (D := (a ⟶ d))
        (Category.assoc Y.1 Y.2.1 X.2.2)
        (Category.assoc Z.1 Z.2.1 Y.2.2) h₄)
  have hT₂₃ : HEq c₁ T₂₃ := outerLeftFirstTensorator_heq a b c d f g
  have hT₁₃ : HEq c₂ T₁₃ := outerLeftSecondTensorator_heq a b c d f g
  have hTailGrouped := heq_vcomp₃_full (D := (a ⟶ d))
    (Category.assoc Y.1 Y.2.1 X.2.2) (Category.assoc Z.1 Z.2.1 Y.2.2)
    h₂ h₃ h₄ h₅ hMiddle hT₁₃ hExit
  have hTail : HEq (rawMiddle ≫ c₂ ≫ eqToHom exit)
      (eqToHom middle ≫ T₁₃ ≫ 𝟙 ((D' ≫ C') ≫ E)) :=
    (heq_of_eq (Category.assoc rawMiddle c₂ (eqToHom exit))).symm.trans hTailGrouped
  have hPacketGrouped := heq_vcomp₃_full (D := (a ⟶ d))
    (Category.assoc Y.1 Y.2.1 X.2.2) (Category.assoc Z.1 Z.2.1 Y.2.2)
    h₀ h₁ h₂ h₅ hEntry hT₂₃ hTail
  have hPacket : HEq (eqToHom entry ≫ c₁ ≫ rawMiddle ≫ c₂ ≫ eqToHom exit)
      (𝟙 (C ≫ Q₀) ≫ T₂₃ ≫ eqToHom middle ≫ T₁₃ ≫ 𝟙 ((D' ≫ C') ≫ E)) :=
    (heq_of_eq (Category.assoc (eqToHom entry) c₁
      (rawMiddle ≫ c₂ ≫ eqToHom exit))).symm.trans hPacketGrouped
  have hLast : T₁₃ ≫ 𝟙 ((D' ≫ C') ≫ E) = T₁₃ := Category.comp_id T₁₃
  exact (heq_of_eq hProduction).trans
    (by simpa only [Category.id_comp, hLast] using hPacket)

private theorem outerRightTensorator_heq (a b c d : B)
    {X Y Z : TricategoryStruct.Hom₃ B a b c d}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    let B₀ := Y.1 ◁ₖ (f.2.1 ▷ₖ X.2.2);
    let C := g.1 ▷ₖ (Y.2.1 ≫ X.2.2);
    let D := Z.1 ◁ₖ (Y.2.1 ◁ₖ f.2.2);
    let middle : (B₀ ≫ C) ≫ D = B₀ ≫ (C ≫ D) := Bicategory.Strict.assoc _ _ _;
    HEq (GrayCategory.tensorator g.1
        ((f.2.1 ▷ₖ X.2.2) ≫ (Y.2.1 ◁ₖ f.2.2))).hom
      (((GrayCategory.tensorator g.1 (f.2.1 ▷ₖ X.2.2)).hom ▷ D) ≫
        eqToHom middle ≫
          (B₀ ◁ (GrayCategory.tensorator g.1 (Y.2.1 ◁ₖ f.2.2)).hom)) := by
  let eta := g.1
  let theta := f.2.1 ▷ₖ X.2.2
  let theta' := Y.2.1 ◁ₖ f.2.2
  let G := eta ▷ₖ (X.2.1 ≫ X.2.2)
  let B₀ := Y.1 ◁ₖ theta
  let C := eta ▷ₖ (Y.2.1 ≫ X.2.2)
  let D := Z.1 ◁ₖ theta'
  let C' := eta ▷ₖ (Y.2.1 ≫ Y.2.2)
  let D' := Y.1 ◁ₖ theta'
  let entry : G ≫ (Z.1 ◁ₖ (theta ≫ theta')) =
      (G ≫ (Z.1 ◁ₖ theta)) ≫ D := by
    rw [GrayCategoryOps.whiskerL_comp₂]
    exact (Bicategory.Strict.assoc _ _ _).symm
  let middle : (B₀ ≫ C) ≫ D = B₀ ≫ (C ≫ D) := Bicategory.Strict.assoc _ _ _
  let exit : B₀ ≫ (D' ≫ C') = (Y.1 ◁ₖ (theta ≫ theta')) ≫ C' := by
    rw [GrayCategoryOps.whiskerL_comp₂]
    exact (Bicategory.Strict.assoc _ _ _).symm
  let T₁₂ := (GrayCategory.tensorator eta theta).hom ▷ D
  let T₁₃ := B₀ ◁ (GrayCategory.tensorator eta theta').hom
  change HEq (GrayCategory.tensorator eta (theta ≫ theta')).hom
    (T₁₂ ≫ eqToHom middle ≫ T₁₃)
  have hProduction : (GrayCategory.tensorator eta (theta ≫ theta')).hom =
      eqToHom entry ≫ T₁₂ ≫ eqToHom middle ≫ T₁₃ ≫ eqToHom exit := by
    rw [GrayCategory.tensorator_comp_right]
    dsimp only [eta, theta, theta', G, B₀, C, D, C', D', entry, middle, exit, T₁₂, T₁₃]
    simp only [bicategoricalComp, BicategoricalCoherence.assoc_iso,
      BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerRight_iso,
      BicategoricalCoherence.assoc'_iso,
      Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
      Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
      whiskerRightIso_hom, id_whiskerRight, Bicategory.eqToHom_whiskerRight,
      Bicategory.whiskerLeft_eqToHom, ← Category.assoc, eqToHom_trans,
      Category.id_comp, Category.comp_id]
  have hRegroup :
      eqToHom entry ≫ T₁₂ ≫ eqToHom middle ≫ T₁₃ ≫ eqToHom exit =
        eqToHom entry ≫ (T₁₂ ≫ eqToHom middle ≫ T₁₃) ≫ eqToHom exit := by
    simp only [Category.assoc]
  exact (heq_of_eq hProduction).trans
    ((heq_of_eq hRegroup).trans
      ((eqToHom_comp_heq ..).trans (comp_eqToHom_heq ..)))

set_option backward.isDefEq.respectTransparency false in
set_option linter.style.haveILetI false in
private theorem triAssocCompLMapComp_core_heq (a b c d : B)
    {X Y Z : TricategoryStruct.Hom₃ B a b c d}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    letI := toTricategoryStruct B;
    let f₁₂ : (X.1, X.2.1) ⟶ (Y.1, Y.2.1) := Prod.mkHom f.1 f.2.1;
    let g₁₂ : (Y.1, Y.2.1) ⟶ (Z.1, Z.2.1) := Prod.mkHom g.1 g.2.1;
    let first := ((((f.1 ▷ₖ X.2.1) ◁
      ((GrayCategory.tensorator g.1 f.2.1).hom ▷ (Z.1 ◁ₖ g.2.1))) ▷₃ₖ X.2.2) ▷
        ((Z.1 ≫ Z.2.1) ◁ₖ (f.2.2 ≫ g.2.2)));
    let middle := triAssocMapCompMiddleLeft_eq a b c d f g;
    let second := ((compPseudofunctor a b c).map f₁₂ ▷ₖ X.2.2) ◁
      ((GrayCategory.tensorator ((compPseudofunctor a b c).map g₁₂) f.2.2).hom ▷
        ((Z.1 ≫ Z.2.1) ◁ₖ g.2.2));
    HEq ((TricategoryStruct.compL a b c d).mapComp f g).hom
      (first ≫ eqToHom middle ≫ second) := by
  letI := toTricategoryStruct B
  let f₁₂ : (X.1, X.2.1) ⟶ (Y.1, Y.2.1) := Prod.mkHom f.1 f.2.1
  let g₁₂ : (Y.1, Y.2.1) ⟶ (Z.1, Z.2.1) := Prod.mkHom g.1 g.2.1
  let u := (compPseudofunctor a b c).map f₁₂
  let v := (compPseudofunctor a b c).map g₁₂
  let outerF : (X.1 ≫ X.2.1, X.2.2) ⟶ (Y.1 ≫ Y.2.1, Y.2.2) :=
    Prod.mkHom u f.2.2
  let outerG : (Y.1 ≫ Y.2.1, Y.2.2) ⟶ (Z.1 ≫ Z.2.1, Z.2.2) :=
    Prod.mkHom v g.2.2
  let P : (X.1 ≫ X.2.1, X.2.2) ⟶ (Z.1 ≫ Z.2.1, Z.2.2) :=
    Prod.mkHom ((compPseudofunctor a b c).map (f₁₂ ≫ g₁₂)) (f.2.2 ≫ g.2.2)
  let Q : (X.1 ≫ X.2.1, X.2.2) ⟶ (Z.1 ≫ Z.2.1, Z.2.2) :=
    Prod.mkHom (u ≫ v) (f.2.2 ≫ g.2.2)
  let tail := (Z.1 ≫ Z.2.1) ◁ₖ (f.2.2 ≫ g.2.2)
  let first := ((((f.1 ▷ₖ X.2.1) ◁
    ((GrayCategory.tensorator g.1 f.2.1).hom ▷ (Z.1 ◁ₖ g.2.1))) ▷₃ₖ X.2.2) ▷ tail)
  let middle := triAssocMapCompMiddleLeft_eq a b c d f g
  let second := (u ▷ₖ X.2.2) ◁
    ((GrayCategory.tensorator v f.2.2).hom ▷ ((Z.1 ≫ Z.2.1) ◁ₖ g.2.2))
  have eSrc := triCompMapComp_coreSrc_eq f₁₂ g₁₂
  have eTgt := triCompMapComp_coreTgt_eq f₁₂ g₁₂
  have hInner := triCompMapComp_hom_heq f₁₂ g₁₂
  have hLift := grayWhiskerR₃_heq_of_heq eSrc eTgt hInner X.2.2
  have hLiftTail := heq_whiskerRight_full (D := (a ⟶ d)) (h := tail) (h' := tail)
    rfl rfl rfl
    (heq_of_eq (congrArg (fun T => T ▷ₖ X.2.2) eSrc))
    (heq_of_eq (congrArg (fun T => T ▷ₖ X.2.2) eTgt)) HEq.rfl hLift
  have hStage := triCompMap₂_fst_heq
    ((compPseudofunctor a b c).mapComp f₁₂ g₁₂).hom (f.2.2 ≫ g.2.2)
  have hFirst : HEq
      ((compPseudofunctor a c d).map₂
        (Prod.mkHom ((compPseudofunctor a b c).mapComp f₁₂ g₁₂).hom
          (𝟙 (f.2.2 ≫ g.2.2)) : P ⟶ Q)) first := by
    simpa only [u, v, f₁₂, g₁₂, first, tail] using hStage.trans hLiftTail
  have hOuter := triCompMapComp_hom_heq outerF outerG
  have hTail : HEq ((compPseudofunctor a c d).mapComp outerF outerG).hom
      (eqToHom middle ≫ second) :=
    hOuter.trans (eqToHom_comp_heq ..).symm
  have h₀ := congrArg (fun T => (T ▷ₖ X.2.2) ≫ tail) eSrc
  have h₁ := congrArg (fun T => (T ▷ₖ X.2.2) ≫ tail) eTgt
  have h₂ := triCompMapComp_coreTgt_eq outerF outerG
  simp only [TricategoryStruct.compL_mapComp_hom_component]
  change HEq
    (((compPseudofunctor a c d).map₂
        (Prod.mkHom ((compPseudofunctor a b c).mapComp f₁₂ g₁₂).hom
          (𝟙 (f.2.2 ≫ g.2.2)) : P ⟶ Q)) ≫
      ((compPseudofunctor a c d).mapComp outerF outerG).hom)
    (first ≫ eqToHom middle ≫ second)
  exact heq_comp h₀ h₁ h₂ hFirst hTail

set_option backward.isDefEq.respectTransparency false in
set_option linter.style.haveILetI false in
private theorem triAssocCompRMapComp_core_heq (a b c d : B)
    {X Y Z : TricategoryStruct.Hom₃ B a b c d}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    letI := toTricategoryStruct B;
    let first := ((f.1 ≫ g.1) ▷ₖ (X.2.1 ≫ X.2.2)) ◁
      (Z.1 ◁₃ₖ ((f.2.1 ▷ₖ X.2.2) ◁
        ((GrayCategory.tensorator g.2.1 f.2.2).hom ▷ (Z.2.1 ◁ₖ g.2.2))));
    let middle := triAssocMapCompMiddleRight_eq a b c d f g;
    let second := (f.1 ▷ₖ (X.2.1 ≫ X.2.2)) ◁
      ((GrayCategory.tensorator g.1 ((compPseudofunctor b c d).map f.2)).hom ▷
        (Z.1 ◁ₖ (compPseudofunctor b c d).map g.2));
    HEq ((TricategoryStruct.compR a b c d).mapComp f g).hom
      (first ≫ eqToHom middle ≫ second) := by
  letI := toTricategoryStruct B
  let u := (compPseudofunctor b c d).map f.2
  let v := (compPseudofunctor b c d).map g.2
  let outerF : (X.1, X.2.1 ≫ X.2.2) ⟶ (Y.1, Y.2.1 ≫ Y.2.2) :=
    Prod.mkHom f.1 u
  let outerG : (Y.1, Y.2.1 ≫ Y.2.2) ⟶ (Z.1, Z.2.1 ≫ Z.2.2) :=
    Prod.mkHom g.1 v
  let P : (X.1, X.2.1 ≫ X.2.2) ⟶ (Z.1, Z.2.1 ≫ Z.2.2) :=
    Prod.mkHom (f.1 ≫ g.1) ((compPseudofunctor b c d).map (f.2 ≫ g.2))
  let Q : (X.1, X.2.1 ≫ X.2.2) ⟶ (Z.1, Z.2.1 ≫ Z.2.2) :=
    Prod.mkHom (f.1 ≫ g.1) (u ≫ v)
  let p := (f.1 ≫ g.1) ▷ₖ (X.2.1 ≫ X.2.2)
  let first := p ◁
    (Z.1 ◁₃ₖ ((f.2.1 ▷ₖ X.2.2) ◁
      ((GrayCategory.tensorator g.2.1 f.2.2).hom ▷ (Z.2.1 ◁ₖ g.2.2))))
  let middle := triAssocMapCompMiddleRight_eq a b c d f g
  let second := (f.1 ▷ₖ (X.2.1 ≫ X.2.2)) ◁
    ((GrayCategory.tensorator g.1 u).hom ▷ (Z.1 ◁ₖ v))
  have eSrc := triCompMapComp_coreSrc_eq f.2 g.2
  have eTgt := triCompMapComp_coreTgt_eq f.2 g.2
  have hInner := triCompMapComp_hom_heq f.2 g.2
  have hLift := grayWhiskerL₃_heq_of_heq Z.1 eSrc eTgt hInner
  have hLiftLeft := heq_whiskerLeft_full (D := (a ⟶ d)) (f := p) (f' := p)
    rfl rfl rfl HEq.rfl
    (heq_of_eq (congrArg (fun T => Z.1 ◁ₖ T) eSrc))
    (heq_of_eq (congrArg (fun T => Z.1 ◁ₖ T) eTgt)) hLift
  have hStage := triCompMap₂_snd_heq (f.1 ≫ g.1)
    ((compPseudofunctor b c d).mapComp f.2 g.2).hom
  have hFirst : HEq
      ((compPseudofunctor a b d).map₂
        (Prod.mkHom (𝟙 (f.1 ≫ g.1))
          ((compPseudofunctor b c d).mapComp f.2 g.2).hom : P ⟶ Q)) first := by
    simpa only [u, v, first, p] using hStage.trans hLiftLeft
  have hOuter := triCompMapComp_hom_heq outerF outerG
  have hTail : HEq ((compPseudofunctor a b d).mapComp outerF outerG).hom
      (eqToHom middle ≫ second) :=
    hOuter.trans (eqToHom_comp_heq ..).symm
  have h₀ := congrArg (fun T => p ≫ (Z.1 ◁ₖ T)) eSrc
  have h₁ := congrArg (fun T => p ≫ (Z.1 ◁ₖ T)) eTgt
  have h₂ := triCompMapComp_coreTgt_eq outerF outerG
  change HEq
    (((compPseudofunctor a b d).map₂
        (Prod.mkHom (𝟙 (f.1 ≫ g.1))
          ((compPseudofunctor b c d).mapComp f.2 g.2).hom : P ⟶ Q)) ≫
      ((compPseudofunctor a b d).mapComp outerF outerG).hom)
    (first ≫ eqToHom middle ≫ second)
  exact heq_comp h₀ h₁ h₂ hFirst hTail


private theorem triAssocMapCompSecondLeft_packet (a b c d : B)
    {X Y Z : TricategoryStruct.Hom₃ B a b c d}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    let A := f.1 ▷ₖ (X.2.1 ≫ X.2.2);
    let B₀ := Y.1 ◁ₖ (f.2.1 ▷ₖ X.2.2);
    let C := g.1 ▷ₖ (Y.2.1 ≫ X.2.2);
    let D := Z.1 ◁ₖ (Y.2.1 ◁ₖ f.2.2);
    let E := Z.1 ◁ₖ (g.2.1 ▷ₖ Y.2.2);
    let F := Z.1 ◁ₖ (Z.2.1 ◁ₖ g.2.2);
    let D' := Y.1 ◁ₖ (Y.2.1 ◁ₖ f.2.2);
    let C' := g.1 ▷ₖ (Y.2.1 ≫ Y.2.2);
    let P₁ := B₀ ≫ C;
    let Q₀ := Z.1 ◁ₖ ((g.2.1 ▷ₖ X.2.2) ≫ (Z.2.1 ◁ₖ f.2.2));
    let Q₁ := Z.1 ◁ₖ ((Y.2.1 ◁ₖ f.2.2) ≫ (g.2.1 ▷ₖ Y.2.2));
    let middle : A ≫ ((P₁ ≫ Q₁) ≫ F) =
        (A ≫ B₀) ≫ ((C ≫ D) ≫ (E ≫ F)) := by
      simp only [P₁, Q₁, D, E, GrayCategoryOps.whiskerL_comp₂,
        Bicategory.Strict.assoc];
    HEq (((((f.1 ▷ₖ X.2.1) ≫ (Y.1 ◁ₖ f.2.1)) ▷ₖ X.2.2) ≫
        ((((g.1 ▷ₖ Y.2.1) ≫ (Z.1 ◁ₖ g.2.1)) ▷ₖ X.2.2) ≫
          ((Z.1 ≫ Z.2.1) ◁ₖ f.2.2)) ≫ ((Z.1 ≫ Z.2.1) ◁ₖ g.2.2)))
      (A ≫ ((P₁ ≫ Q₀) ≫ F)) ∧
    HEq (((((f.1 ▷ₖ X.2.1) ≫ (Y.1 ◁ₖ f.2.1)) ▷ₖ X.2.2) ≫
        (((Y.1 ≫ Y.2.1) ◁ₖ f.2.2) ≫
          (((g.1 ▷ₖ Y.2.1) ≫ (Z.1 ◁ₖ g.2.1)) ▷ₖ Y.2.2)) ≫
            ((Z.1 ≫ Z.2.1) ◁ₖ g.2.2)))
      ((A ≫ B₀) ≫ ((D' ≫ C') ≫ (E ≫ F))) ∧
    HEq (((((f.1 ▷ₖ X.2.1) ≫ (Y.1 ◁ₖ f.2.1)) ▷ₖ X.2.2) ◁
        ((GrayCategory.tensorator ((g.1 ▷ₖ Y.2.1) ≫ (Z.1 ◁ₖ g.2.1))
          f.2.2).hom ▷ ((Z.1 ≫ Z.2.1) ◁ₖ g.2.2))))
      ((A ◁ ((P₁ ◁ (Z.1 ◁₃ₖ (GrayCategory.tensorator g.2.1 f.2.2).hom)) ▷ F)) ≫
        eqToHom middle ≫
          ((A ≫ B₀) ◁ ((GrayCategory.tensorator g.1 (Y.2.1 ◁ₖ f.2.2)).hom ▷
            (E ≫ F)))) := by
  let A := f.1 ▷ₖ (X.2.1 ≫ X.2.2)
  let B₀ := Y.1 ◁ₖ (f.2.1 ▷ₖ X.2.2)
  let C := g.1 ▷ₖ (Y.2.1 ≫ X.2.2)
  let D := Z.1 ◁ₖ (Y.2.1 ◁ₖ f.2.2)
  let E := Z.1 ◁ₖ (g.2.1 ▷ₖ Y.2.2)
  let F := Z.1 ◁ₖ (Z.2.1 ◁ₖ g.2.2)
  let D' := Y.1 ◁ₖ (Y.2.1 ◁ₖ f.2.2)
  let C' := g.1 ▷ₖ (Y.2.1 ≫ Y.2.2)
  let U := A ≫ B₀
  let P₁ := B₀ ≫ C
  let Q₀ := Z.1 ◁ₖ ((g.2.1 ▷ₖ X.2.2) ≫ (Z.2.1 ◁ₖ f.2.2))
  let Q₁ := Z.1 ◁ₖ ((Y.2.1 ◁ₖ f.2.2) ≫ (g.2.1 ▷ₖ Y.2.2))
  let sigma₂₃ := Z.1 ◁₃ₖ (GrayCategory.tensorator g.2.1 f.2.2).hom
  let sigma₁₃ := (GrayCategory.tensorator g.1 (Y.2.1 ◁ₖ f.2.2)).hom
  let innerMiddle : C ≫ Q₁ = (C ≫ D) ≫ E := by
    simp only [Q₁, D, E, GrayCategoryOps.whiskerL_comp₂, Bicategory.Strict.assoc]
  let middle : A ≫ ((P₁ ≫ Q₁) ≫ F) = U ≫ ((C ≫ D) ≫ (E ≫ F)) := by
    simp only [U, P₁, Q₁, D, E, GrayCategoryOps.whiskerL_comp₂,
      Bicategory.Strict.assoc]
  let Gamma₂₃ := C ◁ sigma₂₃
  let Gamma₁₃ := sigma₁₃ ▷ E
  let L₂₃ := U ◁ (Gamma₂₃ ▷ F)
  let Lm := U ◁ (eqToHom innerMiddle ▷ F)
  let L₁₃ := U ◁ (Gamma₁₃ ▷ F)
  let T₂₃ := A ◁ ((P₁ ◁ sigma₂₃) ▷ F)
  let T₁₃ := U ◁ (sigma₁₃ ▷ (E ≫ F))
  change HEq _ (A ≫ ((P₁ ≫ Q₀) ≫ F)) ∧
    HEq _ (U ≫ ((D' ≫ C') ≫ (E ≫ F))) ∧
    HEq _ (T₂₃ ≫ eqToHom middle ≫ T₁₃)
  have hHead := gray_assocHead_heq f.1 f.2.1 X.2.2
  have hTail := gray_comp_whiskerL_heq Z.1 Z.2.1 g.2.2
  have hSigmaSrc₀ := Bicategory.heq_bicat_comp (H := (a ⟶ d))
    (Category.assoc Y.1 Y.2.1 X.2.2)
    (Category.assoc Z.1 Z.2.1 X.2.2)
    (Category.assoc Z.1 Z.2.1 Y.2.2)
    (gray_assocHead_heq g.1 g.2.1 X.2.2)
    (gray_comp_whiskerL_heq Z.1 Z.2.1 f.2.2)
  have eSigmaSrc : (C ≫ (Z.1 ◁ₖ (g.2.1 ▷ₖ X.2.2))) ≫
      (Z.1 ◁ₖ (Z.2.1 ◁ₖ f.2.2)) = C ≫ Q₀ := by
    simp only [Q₀, GrayCategoryOps.whiskerL_comp₂, Bicategory.Strict.assoc]
  have hSigmaSrc := hSigmaSrc₀.trans (heq_of_eq eSigmaSrc)
  have hSigmaTgt₀ := Bicategory.heq_bicat_comp (H := (a ⟶ d))
    (Category.assoc Y.1 Y.2.1 X.2.2)
    (Category.assoc Y.1 Y.2.1 Y.2.2)
    (Category.assoc Z.1 Z.2.1 Y.2.2)
    (gray_comp_whiskerL_heq Y.1 Y.2.1 f.2.2)
    (gray_assocHead_heq g.1 g.2.1 Y.2.2)
  have hSigmaTgt : HEq
      (((Y.1 ≫ Y.2.1) ◁ₖ f.2.2) ≫
        (((g.1 ▷ₖ Y.2.1) ≫ (Z.1 ◁ₖ g.2.1)) ▷ₖ Y.2.2))
      ((D' ≫ C') ≫ E) :=
    hSigmaTgt₀.trans (heq_of_eq (Bicategory.Strict.assoc D' C' E).symm)
  have hSigma : HEq
      (GrayCategory.tensorator ((g.1 ▷ₖ Y.2.1) ≫ (Z.1 ◁ₖ g.2.1)) f.2.2).hom
      (Gamma₂₃ ≫ eqToHom innerMiddle ≫ Gamma₁₃) :=
    outerLeftTensorator_heq a b c d f g
  have hSigmaTail := heq_whiskerRight_full (D := (a ⟶ d))
    (h := (Z.1 ≫ Z.2.1) ◁ₖ g.2.2) (h' := F)
    (Category.assoc Y.1 Y.2.1 X.2.2)
    (Category.assoc Z.1 Z.2.1 Y.2.2)
    (Category.assoc Z.1 Z.2.1 Z.2.2) hSigmaSrc hSigmaTgt hTail hSigma
  have hSourceTail := Bicategory.heq_bicat_comp (H := (a ⟶ d))
    (Category.assoc Y.1 Y.2.1 X.2.2)
    (Category.assoc Z.1 Z.2.1 Y.2.2)
    (Category.assoc Z.1 Z.2.1 Z.2.2) hSigmaSrc hTail
  have hTargetTail := Bicategory.heq_bicat_comp (H := (a ⟶ d))
    (Category.assoc Y.1 Y.2.1 X.2.2)
    (Category.assoc Z.1 Z.2.1 Y.2.2)
    (Category.assoc Z.1 Z.2.1 Z.2.2) hSigmaTgt hTail
  have hRawLift := heq_whiskerLeft_full (D := (a ⟶ d))
    (f := ((f.1 ▷ₖ X.2.1) ≫ (Y.1 ◁ₖ f.2.1)) ▷ₖ X.2.2) (f' := U)
    (Category.assoc X.1 X.2.1 X.2.2)
    (Category.assoc Y.1 Y.2.1 X.2.2)
    (Category.assoc Z.1 Z.2.1 Z.2.2) hHead hSourceTail hTargetTail hSigmaTail
  have hDistribute : U ◁ ((Gamma₂₃ ≫ eqToHom innerMiddle ≫ Gamma₁₃) ▷ F) =
      L₂₃ ≫ Lm ≫ L₁₃ := by
    simp only [L₂₃, Lm, L₁₃, comp_whiskerRight, whiskerLeft_comp]
  have hBC := (comp_whiskerLeft_heq B₀ C sigma₂₃).symm
  have hBCTail := heq_whiskerRight_full (D := (a ⟶ d)) (h := F) (h' := F)
    rfl rfl rfl (heq_of_eq (Bicategory.Strict.assoc B₀ C Q₀).symm)
    (heq_of_eq (Bicategory.Strict.assoc B₀ C Q₁).symm) HEq.rfl hBC
  have hInner := (whisker_assoc_heq B₀ (C ◁ sigma₂₃) F).symm.trans hBCTail
  have eB₀ : B₀ ≫ ((C ≫ Q₀) ≫ F) = (P₁ ≫ Q₀) ≫ F := by
    simp only [P₁, Bicategory.Strict.assoc]
  have eB₁ : B₀ ≫ ((C ≫ Q₁) ≫ F) = (P₁ ≫ Q₁) ≫ F := by
    simp only [P₁, Bicategory.Strict.assoc]
  have hLiftB : HEq (A ◁ (B₀ ◁ ((C ◁ sigma₂₃) ▷ F))) T₂₃ :=
    Bicategory.heq_whiskerLeft rfl eB₀ eB₁ hInner
  have h₂₃ : HEq L₂₃ T₂₃ :=
    (comp_whiskerLeft_heq A B₀ (Gamma₂₃ ▷ F)).trans hLiftB
  have h₁₃ : HEq L₁₃ T₁₃ :=
    Bicategory.heq_whiskerLeft rfl
      (Bicategory.Strict.assoc (C ≫ D) E F)
      (Bicategory.Strict.assoc (D' ≫ C') E F)
      (whiskerRight_comp_heq sigma₁₃ E F).symm
  have h₀ : U ≫ ((C ≫ Q₀) ≫ F) = A ≫ ((P₁ ≫ Q₀) ≫ F) := by
    simp only [U, P₁, Bicategory.Strict.assoc]
  have h₁ : U ≫ ((C ≫ Q₁) ≫ F) = A ≫ ((P₁ ≫ Q₁) ≫ F) := by
    simp only [U, P₁, Bicategory.Strict.assoc]
  have h₂ : U ≫ (((C ≫ D) ≫ E) ≫ F) = U ≫ ((C ≫ D) ≫ (E ≫ F)) :=
    congrArg (fun T => U ≫ T) (Bicategory.Strict.assoc (C ≫ D) E F)
  have h₃ : U ≫ (((D' ≫ C') ≫ E) ≫ F) = U ≫ ((D' ≫ C') ≫ (E ≫ F)) :=
    congrArg (fun T => U ≫ T) (Bicategory.Strict.assoc (D' ≫ C') E F)
  let liftedMiddle := congrArg (fun T => U ≫ (T ≫ F)) innerMiddle
  have hLiftedMiddle : Lm = eqToHom liftedMiddle := by
    simp only [Lm, Bicategory.eqToHom_whiskerRight,
      Bicategory.whiskerLeft_eqToHom]
  have hMiddle : HEq Lm (eqToHom middle) :=
    (heq_of_eq hLiftedMiddle).trans
      ((eqToHom_heq_id_dom _ _ liftedMiddle).trans
        ((id_heq_of_eq h₁).trans (eqToHom_heq_id_dom _ _ middle).symm))
  have hPackets := CategoryTheory.groupedPasting₃_heq h₀ h₁ h₂ h₃ h₂₃ hMiddle h₁₃
  have hStart := (Bicategory.heq_bicat_comp (H := (a ⟶ d))
    (Category.assoc X.1 X.2.1 X.2.2)
    (Category.assoc Y.1 Y.2.1 X.2.2)
    (Category.assoc Z.1 Z.2.1 Z.2.2) hHead hSourceTail).trans (heq_of_eq h₀)
  have hEnd := (Bicategory.heq_bicat_comp (H := (a ⟶ d))
    (Category.assoc X.1 X.2.1 X.2.2)
    (Category.assoc Y.1 Y.2.1 X.2.2)
    (Category.assoc Z.1 Z.2.1 Z.2.2) hHead hTargetTail).trans (heq_of_eq h₃)
  exact ⟨hStart, hEnd, hRawLift.trans ((heq_of_eq hDistribute).trans hPackets)⟩

private theorem triAssocMapCompSecondRight_packet (a b c d : B)
    {X Y Z : TricategoryStruct.Hom₃ B a b c d}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    let A := f.1 ▷ₖ (X.2.1 ≫ X.2.2);
    let B₀ := Y.1 ◁ₖ (f.2.1 ▷ₖ X.2.2);
    let C := g.1 ▷ₖ (Y.2.1 ≫ X.2.2);
    let D := Z.1 ◁ₖ (Y.2.1 ◁ₖ f.2.2);
    let E := Z.1 ◁ₖ (g.2.1 ▷ₖ Y.2.2);
    let F := Z.1 ◁ₖ (Z.2.1 ◁ₖ g.2.2);
    let D' := Y.1 ◁ₖ (Y.2.1 ◁ₖ f.2.2);
    let C' := g.1 ▷ₖ (Y.2.1 ≫ Y.2.2);
    let P₀ := (g.1 ▷ₖ (X.2.1 ≫ X.2.2)) ≫ (Z.1 ◁ₖ (f.2.1 ▷ₖ X.2.2));
    let P₁ := B₀ ≫ C;
    let Q₁ := Z.1 ◁ₖ ((Y.2.1 ◁ₖ f.2.2) ≫ (g.2.1 ▷ₖ Y.2.2));
    let middle : A ≫ ((P₁ ≫ Q₁) ≫ F) =
        (A ≫ B₀) ≫ ((C ≫ D) ≫ (E ≫ F)) := by
      simp only [P₁, Q₁, D, E, GrayCategoryOps.whiskerL_comp₂,
        Bicategory.Strict.assoc];
    let mapF := (f.2.1 ▷ₖ X.2.2) ≫ (Y.2.1 ◁ₖ f.2.2);
    let mapG := (g.2.1 ▷ₖ Y.2.2) ≫ (Z.2.1 ◁ₖ g.2.2);
    HEq (A ≫ (((g.1 ▷ₖ (X.2.1 ≫ X.2.2)) ≫ (Z.1 ◁ₖ mapF)) ≫
        (Z.1 ◁ₖ mapG))) (A ≫ ((P₀ ≫ Q₁) ≫ F)) ∧
    HEq (A ≫ (((Y.1 ◁ₖ mapF) ≫ (g.1 ▷ₖ (Y.2.1 ≫ Y.2.2))) ≫
        (Z.1 ◁ₖ mapG))) ((A ≫ B₀) ≫ ((D' ≫ C') ≫ (E ≫ F))) ∧
    HEq (A ◁ ((GrayCategory.tensorator g.1 mapF).hom ▷ (Z.1 ◁ₖ mapG)))
      ((A ◁ (((GrayCategory.tensorator g.1 (f.2.1 ▷ₖ X.2.2)).hom ▷ Q₁) ▷ F)) ≫
        eqToHom middle ≫
          ((A ≫ B₀) ◁ ((GrayCategory.tensorator g.1 (Y.2.1 ◁ₖ f.2.2)).hom ▷
            (E ≫ F)))) := by
  let A := f.1 ▷ₖ (X.2.1 ≫ X.2.2)
  let B₀ := Y.1 ◁ₖ (f.2.1 ▷ₖ X.2.2)
  let C := g.1 ▷ₖ (Y.2.1 ≫ X.2.2)
  let D := Z.1 ◁ₖ (Y.2.1 ◁ₖ f.2.2)
  let E := Z.1 ◁ₖ (g.2.1 ▷ₖ Y.2.2)
  let F := Z.1 ◁ₖ (Z.2.1 ◁ₖ g.2.2)
  let D' := Y.1 ◁ₖ (Y.2.1 ◁ₖ f.2.2)
  let C' := g.1 ▷ₖ (Y.2.1 ≫ Y.2.2)
  let U := A ≫ B₀
  let P₀ := (g.1 ▷ₖ (X.2.1 ≫ X.2.2)) ≫ (Z.1 ◁ₖ (f.2.1 ▷ₖ X.2.2))
  let P₁ := B₀ ≫ C
  let Q₁ := Z.1 ◁ₖ ((Y.2.1 ◁ₖ f.2.2) ≫ (g.2.1 ▷ₖ Y.2.2))
  let theta := f.2.1 ▷ₖ X.2.2
  let theta' := Y.2.1 ◁ₖ f.2.2
  let mapF := theta ≫ theta'
  let mapG := (g.2.1 ▷ₖ Y.2.2) ≫ (Z.2.1 ◁ₖ g.2.2)
  let sigma₁₂ := (GrayCategory.tensorator g.1 theta).hom
  let sigma₁₃ := (GrayCategory.tensorator g.1 theta').hom
  let innerMiddle : (B₀ ≫ C) ≫ D = B₀ ≫ (C ≫ D) := Bicategory.Strict.assoc _ _ _
  let middle : A ≫ ((P₁ ≫ Q₁) ≫ F) = U ≫ ((C ≫ D) ≫ (E ≫ F)) := by
    simp only [U, P₁, Q₁, D, E, GrayCategoryOps.whiskerL_comp₂,
      Bicategory.Strict.assoc]
  let Gamma₁₂ := sigma₁₂ ▷ D
  let Gamma₁₃ := B₀ ◁ sigma₁₃
  let L₁₂ := A ◁ (Gamma₁₂ ▷ (E ≫ F))
  let Lm := A ◁ (eqToHom innerMiddle ▷ (E ≫ F))
  let L₁₃ := A ◁ (Gamma₁₃ ▷ (E ≫ F))
  let T₁₂ := A ◁ ((sigma₁₂ ▷ Q₁) ▷ F)
  let T₁₃ := U ◁ (sigma₁₃ ▷ (E ≫ F))
  change HEq _ (A ≫ ((P₀ ≫ Q₁) ≫ F)) ∧
    HEq _ (U ≫ ((D' ≫ C') ≫ (E ≫ F))) ∧
    HEq _ (T₁₂ ≫ eqToHom middle ≫ T₁₃)
  have eSigmaSrc : (g.1 ▷ₖ (X.2.1 ≫ X.2.2)) ≫ (Z.1 ◁ₖ mapF) = P₀ ≫ D := by
    simp only [mapF, theta, theta', P₀, D, GrayCategoryOps.whiskerL_comp₂,
      Bicategory.Strict.assoc]
  have eSigmaTgt : (Y.1 ◁ₖ mapF) ≫ (g.1 ▷ₖ (Y.2.1 ≫ Y.2.2)) =
      B₀ ≫ (D' ≫ C') := by
    simp only [mapF, theta, theta', B₀, D', C', GrayCategoryOps.whiskerL_comp₂,
      Bicategory.Strict.assoc]
  have eTail : Z.1 ◁ₖ mapG = E ≫ F :=
    GrayCategoryOps.whiskerL_comp₂ _ _ _
  have hSigma : HEq (GrayCategory.tensorator g.1 mapF).hom
      (Gamma₁₂ ≫ eqToHom innerMiddle ≫ Gamma₁₃) :=
    outerRightTensorator_heq a b c d f g
  have hSigmaTail := heq_whiskerRight_full (D := (a ⟶ d))
    (h := Z.1 ◁ₖ mapG) (h' := E ≫ F) rfl rfl rfl
    (heq_of_eq eSigmaSrc) (heq_of_eq eSigmaTgt) (heq_of_eq eTail) hSigma
  have hSourceTail := Bicategory.heq_bicat_comp (H := (a ⟶ d)) rfl rfl rfl
    (heq_of_eq eSigmaSrc) (heq_of_eq eTail)
  have hTargetTail := Bicategory.heq_bicat_comp (H := (a ⟶ d)) rfl rfl rfl
    (heq_of_eq eSigmaTgt) (heq_of_eq eTail)
  have hRawLift := heq_whiskerLeft_full (D := (a ⟶ d)) (f := A) (f' := A)
    rfl rfl rfl HEq.rfl hSourceTail hTargetTail hSigmaTail
  have hDistribute : A ◁ ((Gamma₁₂ ≫ eqToHom innerMiddle ≫ Gamma₁₃) ▷ (E ≫ F)) =
      L₁₂ ≫ Lm ≫ L₁₃ := by
    simp only [L₁₂, Lm, L₁₃, comp_whiskerRight, whiskerLeft_comp]
  have eSuffix : D ≫ (E ≫ F) = Q₁ ≫ F := by
    simp only [Q₁, D, E, GrayCategoryOps.whiskerL_comp₂, Bicategory.Strict.assoc]
  have hSuffix : HEq (sigma₁₂ ▷ (D ≫ (E ≫ F))) (sigma₁₂ ▷ (Q₁ ≫ F)) :=
    heq_whiskerRight_full (D := (a ⟶ d)) rfl rfl rfl HEq.rfl HEq.rfl
      (heq_of_eq eSuffix) HEq.rfl
  have hInner₁₂ := (whiskerRight_comp_heq sigma₁₂ D (E ≫ F)).symm.trans
    (hSuffix.trans (whiskerRight_comp_heq sigma₁₂ Q₁ F))
  have eP₀ : (P₀ ≫ D) ≫ (E ≫ F) = (P₀ ≫ Q₁) ≫ F := by
    simp only [Q₁, D, E, GrayCategoryOps.whiskerL_comp₂, Bicategory.Strict.assoc]
  have eP₁ : (P₁ ≫ D) ≫ (E ≫ F) = (P₁ ≫ Q₁) ≫ F := by
    simp only [Q₁, D, E, GrayCategoryOps.whiskerL_comp₂, Bicategory.Strict.assoc]
  have h₁₂ : HEq L₁₂ T₁₂ := Bicategory.heq_whiskerLeft rfl eP₀ eP₁ hInner₁₂
  have hLift₁₃ : HEq L₁₃ (A ◁ (B₀ ◁ (sigma₁₃ ▷ (E ≫ F)))) :=
    Bicategory.heq_whiskerLeft rfl
      (Bicategory.Strict.assoc B₀ (C ≫ D) (E ≫ F))
      (Bicategory.Strict.assoc B₀ (D' ≫ C') (E ≫ F))
      (whisker_assoc_heq B₀ sigma₁₃ (E ≫ F))
  have h₁₃ : HEq L₁₃ T₁₃ := hLift₁₃.trans
    (comp_whiskerLeft_heq A B₀ (sigma₁₃ ▷ (E ≫ F))).symm
  have h₀ := congrArg (fun T => A ≫ T) eP₀
  have h₁ := congrArg (fun T => A ≫ T) eP₁
  have h₂ : A ≫ ((B₀ ≫ (C ≫ D)) ≫ (E ≫ F)) = U ≫ ((C ≫ D) ≫ (E ≫ F)) := by
    simp only [U, Bicategory.Strict.assoc]
  have h₃ : A ≫ ((B₀ ≫ (D' ≫ C')) ≫ (E ≫ F)) =
      U ≫ ((D' ≫ C') ≫ (E ≫ F)) := by
    simp only [U, Bicategory.Strict.assoc]
  let liftedMiddle := congrArg (fun T => A ≫ (T ≫ (E ≫ F))) innerMiddle
  have hLiftedMiddle : Lm = eqToHom liftedMiddle := by
    simp only [Lm, Bicategory.eqToHom_whiskerRight, Bicategory.whiskerLeft_eqToHom]
  have hMiddle : HEq Lm (eqToHom middle) :=
    (heq_of_eq hLiftedMiddle).trans
      ((eqToHom_heq_id_dom _ _ liftedMiddle).trans
        ((id_heq_of_eq h₁).trans (eqToHom_heq_id_dom _ _ middle).symm))
  have hPackets := CategoryTheory.groupedPasting₃_heq h₀ h₁ h₂ h₃ h₁₂ hMiddle h₁₃
  have hStart := (Bicategory.heq_bicat_comp (H := (a ⟶ d)) (f := A) (f' := A) rfl rfl rfl
    HEq.rfl hSourceTail).trans (heq_of_eq h₀)
  have hEnd := (Bicategory.heq_bicat_comp (H := (a ⟶ d)) (f := A) (f' := A) rfl rfl rfl
    HEq.rfl hTargetTail).trans (heq_of_eq h₃)
  exact ⟨hStart, hEnd, hRawLift.trans ((heq_of_eq hDistribute).trans hPackets)⟩

set_option backward.isDefEq.respectTransparency false in
set_option linter.style.haveILetI false in
private theorem triAssocMapComp_heq (a b c d : B)
    {X Y Z : TricategoryStruct.Hom₃ B a b c d}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    letI := toTricategoryStruct B;
    HEq ((TricategoryStruct.compL a b c d).mapComp f g).hom
      ((TricategoryStruct.compR a b c d).mapComp f g).hom := by
  letI := toTricategoryStruct B
  let A := f.1 ▷ₖ (X.2.1 ≫ X.2.2)
  let B₀ := Y.1 ◁ₖ (f.2.1 ▷ₖ X.2.2)
  let C := g.1 ▷ₖ (Y.2.1 ≫ X.2.2)
  let D := Z.1 ◁ₖ (Y.2.1 ◁ₖ f.2.2)
  let E := Z.1 ◁ₖ (g.2.1 ▷ₖ Y.2.2)
  let F := Z.1 ◁ₖ (Z.2.1 ◁ₖ g.2.2)
  let U := A ≫ B₀
  let D' := Y.1 ◁ₖ (Y.2.1 ◁ₖ f.2.2)
  let C' := g.1 ▷ₖ (Y.2.1 ≫ Y.2.2)
  let P₀ := (g.1 ▷ₖ (X.2.1 ≫ X.2.2)) ≫ (Z.1 ◁ₖ (f.2.1 ▷ₖ X.2.2))
  let P₁ := B₀ ≫ C
  let Q₀ := Z.1 ◁ₖ ((g.2.1 ▷ₖ X.2.2) ≫ (Z.2.1 ◁ₖ f.2.2))
  let Q₁ := Z.1 ◁ₖ ((Y.2.1 ◁ₖ f.2.2) ≫ (g.2.1 ▷ₖ Y.2.2))
  let sigma₁₂ := (GrayCategory.tensorator g.1 (f.2.1 ▷ₖ X.2.2)).hom
  let sigma₂₃ := Z.1 ◁₃ₖ (GrayCategory.tensorator g.2.1 f.2.2).hom
  let sigma₁₃ := (GrayCategory.tensorator g.1 (Y.2.1 ◁ₖ f.2.2)).hom
  let middle : A ≫ ((P₁ ≫ Q₁) ≫ F) = U ≫ ((C ≫ D) ≫ (E ≫ F)) := by
    simp only [U, P₁, Q₁, D, E, GrayCategoryOps.whiskerL_comp₂,
      Bicategory.Strict.assoc]
  let T₁₂₀ := A ◁ ((sigma₁₂ ▷ Q₀) ▷ F)
  let T₂₃₁ := A ◁ ((P₁ ◁ sigma₂₃) ▷ F)
  let T₂₃₀ := A ◁ ((P₀ ◁ sigma₂₃) ▷ F)
  let T₁₂₁ := A ◁ ((sigma₁₂ ▷ Q₁) ▷ F)
  let T₁₃ := U ◁ (sigma₁₃ ▷ (E ≫ F))
  let L₁ := ((((f.1 ▷ₖ X.2.1) ◁
    ((GrayCategory.tensorator g.1 f.2.1).hom ▷ (Z.1 ◁ₖ g.2.1))) ▷₃ₖ X.2.2) ▷
      ((Z.1 ≫ Z.2.1) ◁ₖ (f.2.2 ≫ g.2.2)))
  let mL := triAssocMapCompMiddleLeft_eq a b c d f g
  let L₂ := ((((f.1 ▷ₖ X.2.1) ≫ (Y.1 ◁ₖ f.2.1)) ▷ₖ X.2.2) ◁
    ((GrayCategory.tensorator ((g.1 ▷ₖ Y.2.1) ≫ (Z.1 ◁ₖ g.2.1)) f.2.2).hom ▷
      ((Z.1 ≫ Z.2.1) ◁ₖ g.2.2)))
  let R₁ := ((f.1 ≫ g.1) ▷ₖ (X.2.1 ≫ X.2.2)) ◁
    (Z.1 ◁₃ₖ ((f.2.1 ▷ₖ X.2.2) ◁
      ((GrayCategory.tensorator g.2.1 f.2.2).hom ▷ (Z.2.1 ◁ₖ g.2.2))))
  let mR := triAssocMapCompMiddleRight_eq a b c d f g
  let R₂ := (f.1 ▷ₖ (X.2.1 ≫ X.2.2)) ◁
    ((GrayCategory.tensorator g.1 ((compPseudofunctor b c d).map f.2)).hom ▷
      (Z.1 ◁ₖ (compPseudofunctor b c d).map g.2))
  have hCoreL : HEq ((TricategoryStruct.compL a b c d).mapComp f g).hom
      (L₁ ≫ eqToHom mL ≫ L₂) := triAssocCompLMapComp_core_heq a b c d f g
  have hCoreR : HEq ((TricategoryStruct.compR a b c d).mapComp f g).hom
      (R₁ ≫ eqToHom mR ≫ R₂) := triAssocCompRMapComp_core_heq a b c d f g
  have hLPacket := triAssocMapCompSecondLeft_packet a b c d f g
  have hRPacket := triAssocMapCompSecondRight_packet a b c d f g
  have hLSecond : HEq L₂ (T₂₃₁ ≫ eqToHom middle ≫ T₁₃) := hLPacket.2.2
  have hRSecond : HEq R₂ (T₁₂₁ ≫ eqToHom middle ≫ T₁₃) := hRPacket.2.2
  have eInitialR : (TricategoryStruct.compR a b c d).map (f ≫ g) =
      A ≫ ((P₀ ≫ Q₀) ≫ F) := by
    change ((f.1 ≫ g.1) ▷ₖ (X.2.1 ≫ X.2.2)) ≫
      (Z.1 ◁ₖ (((f.2.1 ≫ g.2.1) ▷ₖ X.2.2) ≫
        (Z.2.1 ◁ₖ (f.2.2 ≫ g.2.2)))) = _
    simp only [A, P₀, Q₀, F, GrayCategoryOps.whiskerR_comp₂, GrayCategoryOps.whiskerL_comp₂,
      Bicategory.Strict.assoc]
  have eL₀ : (TricategoryStruct.compL a b c d).map (f ≫ g) =
      (((f.1 ▷ₖ X.2.1) ≫
        (((g.1 ▷ₖ X.2.1) ≫ (Z.1 ◁ₖ f.2.1)) ≫ (Z.1 ◁ₖ g.2.1))) ▷ₖ X.2.2) ≫
          ((Z.1 ≫ Z.2.1) ◁ₖ (f.2.2 ≫ g.2.2)) := by
    change ((((f.1 ≫ g.1) ▷ₖ X.2.1) ≫ (Z.1 ◁ₖ (f.2.1 ≫ g.2.1))) ▷ₖ X.2.2) ≫
      ((Z.1 ≫ Z.2.1) ◁ₖ (f.2.2 ≫ g.2.2)) = _
    simp only [GrayCategoryOps.whiskerR_comp₂, GrayCategoryOps.whiskerL_comp₂,
      Bicategory.Strict.assoc]
  have eR₀ : (TricategoryStruct.compR a b c d).map (f ≫ g) =
      ((f.1 ≫ g.1) ▷ₖ (X.2.1 ≫ X.2.2)) ≫
        (Z.1 ◁ₖ ((f.2.1 ▷ₖ X.2.2) ≫
          (((g.2.1 ▷ₖ X.2.2) ≫ (Z.2.1 ◁ₖ f.2.2)) ≫ (Z.2.1 ◁ₖ g.2.2)))) := by
    change ((f.1 ≫ g.1) ▷ₖ (X.2.1 ≫ X.2.2)) ≫
      (Z.1 ◁ₖ (((f.2.1 ≫ g.2.1) ▷ₖ X.2.2) ≫
        (Z.2.1 ◁ₖ (f.2.2 ≫ g.2.2)))) = _
    simp only [GrayCategoryOps.whiskerR_comp₂, GrayCategoryOps.whiskerL_comp₂,
      Bicategory.Strict.assoc]
  have hLStart := (heq_of_eq eL₀).symm.trans
    ((triAssocMap_heq a b c d (f ≫ g)).trans (heq_of_eq eInitialR))
  have hRStart := heq_of_eq (eR₀.symm.trans eInitialR)
  have hLFirstTgt := (heq_of_eq mL).trans hLPacket.1
  have hRFirstTgt := (heq_of_eq mR).trans hRPacket.1
  have hLFirst : HEq L₁ T₁₂₀ := triAssocMapCompFirstLeft_heq a b c d f g
  have hRFirst : HEq R₁ T₂₃₀ := triAssocMapCompFirstRight_heq a b c d f g
  have hMidL : HEq (eqToHom mL) (𝟙 (A ≫ ((P₁ ≫ Q₀) ≫ F))) :=
    (eqToHom_heq_id_cod _ _ mL).trans
      (id₂_heq_full (D := (a ⟶ d))
        (Category.assoc X.1 X.2.1 X.2.2)
        (Category.assoc Z.1 Z.2.1 Z.2.2) hLPacket.1)
  have hMidR : HEq (eqToHom mR) (𝟙 (A ≫ ((P₀ ≫ Q₁) ≫ F))) :=
    (eqToHom_heq_id_cod _ _ mR).trans
      (id₂_heq_full (D := (a ⟶ d)) rfl rfl hRPacket.1)
  have hLPaste := heq_vcomp₃_full (D := (a ⟶ d))
    (Category.assoc X.1 X.2.1 X.2.2)
    (Category.assoc Z.1 Z.2.1 Z.2.2)
    hLStart hLFirstTgt hLPacket.1 hLPacket.2.1 hLFirst hMidL hLSecond
  have hRPaste := heq_vcomp₃_full (D := (a ⟶ d)) rfl rfl
    hRStart hRFirstTgt hRPacket.1 hRPacket.2.1 hRFirst hMidR hRSecond
  have hIdL : 𝟙 (A ≫ ((P₁ ≫ Q₀) ≫ F)) ≫
      (T₂₃₁ ≫ eqToHom middle ≫ T₁₃) = T₂₃₁ ≫ eqToHom middle ≫ T₁₃ :=
    Category.id_comp _
  have hIdR : 𝟙 (A ≫ ((P₀ ≫ Q₁) ≫ F)) ≫
      (T₁₂₁ ≫ eqToHom middle ≫ T₁₃) = T₁₂₁ ≫ eqToHom middle ≫ T₁₃ :=
    Category.id_comp _
  have hLTriple : HEq (L₁ ≫ eqToHom mL ≫ L₂)
      (T₁₂₀ ≫ T₂₃₁ ≫ eqToHom middle ≫ T₁₃) := by
    simpa only [hIdL] using
      (heq_of_eq (Category.assoc L₁ (eqToHom mL) L₂)).symm.trans hLPaste
  have hRTriple : HEq (R₁ ≫ eqToHom mR ≫ R₂)
      (T₂₃₀ ≫ T₁₂₁ ≫ eqToHom middle ≫ T₁₃) := by
    simpa only [hIdR] using
      (heq_of_eq (Category.assoc R₁ (eqToHom mR) R₂)).symm.trans hRPaste
  have hExchange : T₂₃₀ ≫ T₁₂₁ ≫ eqToHom middle ≫ T₁₃ =
      T₁₂₀ ≫ T₂₃₁ ≫ eqToHom middle ≫ T₁₃ := by
    simpa only [T₂₃₀, T₁₂₁, T₁₂₀, T₂₃₁, T₁₃,
      A, B₀, C, D, E, F, U, P₀, P₁, Q₀, Q₁, sigma₁₂, sigma₂₃, sigma₁₃, middle,
      comp_whiskerRight, whiskerLeft_comp, Category.assoc] using
      triAssocTensoratorExchangeCommon a b c d f g
  exact (hCoreL.trans hLTriple).trans (heq_of_eq hExchange.symm) |>.trans
    (hCoreR.trans hRTriple).symm


private def HasEqMapId {A C : Type*} [Bicategory A] [Bicategory C]
    (F : A ⥤ᵖ C) : Prop :=
  ∀ a, ∃ h : F.map (𝟙 a) = 𝟙 (F.obj a), F.mapId a = eqToIso h

private theorem isoProd_eqToIso {C D : Type*} [Category C] [Category D]
    {X₁ Y₁ : C} {X₂ Y₂ : D} (h₁ : X₁ = Y₁) (h₂ : X₂ = Y₂) :
    Iso.prod (eqToIso h₁) (eqToIso h₂) =
      eqToIso (congrArg₂ Prod.mk h₁ h₂) := by
  cases h₁
  cases h₂
  rfl

private theorem hasEqMapId_comp
    {A C D : Type*} [Bicategory A] [Bicategory C] [Bicategory D]
    {F : A ⥤ᵖ C} {G : C ⥤ᵖ D}
    (hF : HasEqMapId F) (hG : HasEqMapId G) : HasEqMapId (F.comp G) := by
  intro a
  rcases hF a with ⟨p, hp⟩
  rcases hG (F.obj a) with ⟨q, hq⟩
  refine ⟨(congrArg G.map p).trans q, ?_⟩
  rw [Pseudofunctor.comp_mapId, hp, PrelaxFunctor.map₂Iso_eqToIso, hq]
  exact eqToIso_trans _ _

private theorem hasEqMapId_prod
    {A A' C C' : Type*} [Bicategory A] [Bicategory A']
    [Bicategory C] [Bicategory C'] {F : A ⥤ᵖ C} {G : A' ⥤ᵖ C'}
    (hF : HasEqMapId F) (hG : HasEqMapId G) :
    HasEqMapId (Pseudofunctor.prodMap F G) := by
  intro a
  rcases hF a.1 with ⟨p, hp⟩
  rcases hG a.2 with ⟨q, hq⟩
  rw [Pseudofunctor.prodMap_mapId, hp, hq, isoProd_eqToIso]
  exact ⟨_, rfl⟩

set_option linter.style.haveILetI false in
private theorem triAssocCompLMapId_heq (a b c d : B)
    (X : TricategoryStruct.Hom₃ B a b c d) :
    letI := toTricategoryStruct B;
    HEq ((TricategoryStruct.compL a b c d).mapId X).hom
      (𝟙 ((TricategoryStruct.compL a b c d).map (𝟙 X))) := by
  letI := toTricategoryStruct B
  have hCompAB : HasEqMapId (compPseudofunctor a b c) := fun p =>
    ⟨triCompMapId_eq p, rfl⟩
  have hCompAC : HasEqMapId (compPseudofunctor a c d) := fun p =>
    ⟨triCompMapId_eq p, rfl⟩
  have hId : HasEqMapId (Pseudofunctor.id (c ⟶ d)) := fun _ => ⟨rfl, rfl⟩
  have hUnassoc : HasEqMapId (Pseudofunctor.unassoc (a ⟶ b) (b ⟶ c) (c ⟶ d)) :=
    fun _ => ⟨rfl, rfl⟩
  have hProd := hasEqMapId_prod hCompAB hId
  have hInner := hasEqMapId_comp hProd hCompAC
  have hLeft := hasEqMapId_comp hUnassoc hInner
  rcases hLeft X with ⟨p, hp⟩
  have hEq : HEq
      ((((Pseudofunctor.unassoc (a ⟶ b) (b ⟶ c) (c ⟶ d)).comp
        (((compPseudofunctor a b c).prodMap (Pseudofunctor.id (c ⟶ d))).comp
          (compPseudofunctor a c d))).mapId X).hom)
      (𝟙 (((Pseudofunctor.unassoc (a ⟶ b) (b ⟶ c) (c ⟶ d)).comp
        (((compPseudofunctor a b c).prodMap (Pseudofunctor.id (c ⟶ d))).comp
          (compPseudofunctor a c d))).map (𝟙 X))) := by
    exact (heq_of_eq (congrArg Iso.hom hp)).trans (eqToHom_heq_id_dom _ _ p)
  change HEq
    (((Pseudofunctor.unassoc (a ⟶ b) (b ⟶ c) (c ⟶ d)).comp
      (((compPseudofunctor a b c).prodMap (Pseudofunctor.id (c ⟶ d))).comp
        (compPseudofunctor a c d))).mapId X).hom
    (𝟙 (((Pseudofunctor.unassoc (a ⟶ b) (b ⟶ c) (c ⟶ d)).comp
      (((compPseudofunctor a b c).prodMap (Pseudofunctor.id (c ⟶ d))).comp
        (compPseudofunctor a c d))).map (𝟙 X)))
  exact hEq

set_option linter.style.haveILetI false in
private theorem triAssocCompRMapId_heq (a b c d : B)
    (X : TricategoryStruct.Hom₃ B a b c d) :
    letI := toTricategoryStruct B;
    HEq ((TricategoryStruct.compR a b c d).mapId X).hom
      (𝟙 ((TricategoryStruct.compR a b c d).map (𝟙 X))) := by
  letI := toTricategoryStruct B
  have hCompBC : HasEqMapId (compPseudofunctor b c d) := fun p =>
    ⟨triCompMapId_eq p, rfl⟩
  have hCompAD : HasEqMapId (compPseudofunctor a b d) := fun p =>
    ⟨triCompMapId_eq p, rfl⟩
  have hId : HasEqMapId (Pseudofunctor.id (a ⟶ b)) := fun _ => ⟨rfl, rfl⟩
  have hProd := hasEqMapId_prod hId hCompBC
  have hRight := hasEqMapId_comp hProd hCompAD
  rcases hRight X with ⟨p, hp⟩
  have hEq : HEq
      (((((Pseudofunctor.id (a ⟶ b)).prodMap (compPseudofunctor b c d)).comp
        (compPseudofunctor a b d)).mapId X).hom)
      (𝟙 ((((Pseudofunctor.id (a ⟶ b)).prodMap (compPseudofunctor b c d)).comp
        (compPseudofunctor a b d)).map (𝟙 X))) := by
    exact (heq_of_eq (congrArg Iso.hom hp)).trans (eqToHom_heq_id_dom _ _ p)
  change HEq
    (((((Pseudofunctor.id (a ⟶ b)).prodMap (compPseudofunctor b c d)).comp
      (compPseudofunctor a b d)).mapId X).hom)
    (𝟙 ((((Pseudofunctor.id (a ⟶ b)).prodMap (compPseudofunctor b c d)).comp
      (compPseudofunctor a b d)).map (𝟙 X)))
  exact hEq

open scoped Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false in
set_option linter.style.haveILetI false in
private theorem triAssocNaturalityComp_eq (a b c d : B)
    {X Y Z : TricategoryStruct.Hom₃ B a b c d}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    letI := toTricategoryStruct B;
    let appX := eqToHom (Category.assoc X.1 X.2.1 X.2.2);
    let appY := eqToHom (Category.assoc Y.1 Y.2.1 Y.2.2);
    let appZ := eqToHom (Category.assoc Z.1 Z.2.1 Z.2.2);
    eqToHom (triAssocNaturality_eq a b c d (f ≫ g)) ≫
        appX ◁ ((TricategoryStruct.compR a b c d).mapComp f g).hom =
      ((TricategoryStruct.compL a b c d).mapComp f g).hom ▷ appZ ≫
        (α_ ((TricategoryStruct.compL a b c d).map f)
          ((TricategoryStruct.compL a b c d).map g) appZ).hom ≫
        (TricategoryStruct.compL a b c d).map f ◁
          eqToHom (triAssocNaturality_eq a b c d g) ≫
        (α_ ((TricategoryStruct.compL a b c d).map f) appY
          ((TricategoryStruct.compR a b c d).map g)).inv ≫
        eqToHom (triAssocNaturality_eq a b c d f) ▷
          (TricategoryStruct.compR a b c d).map g ≫
        (α_ appX ((TricategoryStruct.compR a b c d).map f)
          ((TricategoryStruct.compR a b c d).map g)).hom := by
  letI := toTricategoryStruct B
  let mapL := ((TricategoryStruct.compL a b c d).mapComp f g).hom
  let mapR := ((TricategoryStruct.compR a b c d).mapComp f g).hom
  change eqToHom (triAssocNaturality_eq a b c d (f ≫ g)) ≫
      eqToHom (Category.assoc X.1 X.2.1 X.2.2) ◁ mapR =
    mapL ▷ eqToHom (Category.assoc Z.1 Z.2.1 Z.2.2) ≫ _
  simp only [Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    Bicategory.whiskerLeft_eqToHom, Bicategory.eqToHom_whiskerRight,
    eqToHom_trans]
  have hMap : HEq mapL mapR := triAssocMapComp_heq a b c d f g
  exact eq_of_heq ((eqToHom_comp_heq ..).trans
    ((Bicategory.eqToHom_whiskerLeft_HEq _ _).trans
      (hMap.symm.trans
        ((Bicategory.whiskerRight_eqToHom_HEq _ _).symm.trans (comp_eqToHom_heq ..).symm))))

/-- Forward associativity comparison: strict outer associativity as a 2-cell,
with naturality from Gray whiskering (`whiskerR_comp₂`, `whiskerL_comp₂`,
`whiskerR_comp`, `whiskerL_whiskerR`, `comp_whiskerL`). -/
noncomputable def associatorHom (a b c d : B) :
    letI := toTricategoryStruct B;
    Pseudofunctor.StrongTrans (TricategoryStruct.compL a b c d)
      (TricategoryStruct.compR a b c d) :=
  letI := toTricategoryStruct B;
  { app := fun X => eqToHom (Category.assoc X.1 X.2.1 X.2.2)
    naturality := fun {X Y} f => eqToIso (by exact triAssocNaturality_eq a b c d f)
    naturality_naturality := fun {X Y} {f g} Γ => by
      have hMap := triAssocMap₂_heq a b c d Γ
      have hLeft : HEq
          ((TricategoryStruct.compL a b c d).map₂ Γ ▷
            eqToHom (Category.assoc Y.1 Y.2.1 Y.2.2))
          ((TricategoryStruct.compL a b c d).map₂ Γ) :=
        Bicategory.whiskerRight_eqToHom_HEq _ _
      have hRight : HEq
          (eqToHom (Category.assoc X.1 X.2.1 X.2.2) ◁
            (TricategoryStruct.compR a b c d).map₂ Γ)
          ((TricategoryStruct.compR a b c d).map₂ Γ) :=
        Bicategory.eqToHom_whiskerLeft_HEq _ _
      have hCore := hLeft.trans hMap |>.trans hRight.symm
      exact eqToHom_square_of_heq
        (triAssocNaturality_eq a b c d f)
        (triAssocNaturality_eq a b c d g) hCore
    naturality_id := fun X => by
      let app := eqToHom (Category.assoc X.1 X.2.1 X.2.2)
      let mapL := ((TricategoryStruct.compL a b c d).mapId X).hom
      let mapR := ((TricategoryStruct.compR a b c d).mapId X).hom
      change eqToHom (triAssocNaturality_eq a b c d (𝟙 X)) ≫ app ◁ mapR =
        mapL ▷ app ≫ (λ_ app).hom ≫ (ρ_ app).inv
      have hMapL := triAssocCompLMapId_heq a b c d X
      have hMapR := triAssocCompRMapId_heq a b c d X
      have hLeft : HEq (eqToHom (triAssocNaturality_eq a b c d (𝟙 X)) ≫
          app ◁ mapR) (𝟙 ((TricategoryStruct.compR a b c d).map (𝟙 X))) :=
        (eqToHom_comp_heq ..).trans
          ((Bicategory.eqToHom_whiskerLeft_HEq _ _).trans hMapR)
      have hFirst : HEq (mapL ▷ app) mapL := Bicategory.whiskerRight_eqToHom_HEq _ _
      have hStrip : HEq (mapL ▷ app ≫ (λ_ app).hom ≫ (ρ_ app).inv)
          (mapL ▷ app) := by
        simp only [Bicategory.Strict.leftUnitor_eqToIso,
          Bicategory.Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv]
        exact (heq_of_eq (Category.assoc _ _ _).symm).trans
          ((comp_eqToHom_heq ..).trans (comp_eqToHom_heq ..))
      have hRight : HEq (mapL ▷ app ≫ (λ_ app).hom ≫ (ρ_ app).inv)
          (𝟙 ((TricategoryStruct.compL a b c d).map (𝟙 X))) :=
        hStrip.trans (hFirst.trans hMapL)
      have hId := id₂_heq_full (D := (a ⟶ d))
        (Category.assoc X.1 X.2.1 X.2.2) (Category.assoc X.1 X.2.1 X.2.2)
        (triAssocMap_heq a b c d (𝟙 X))
      exact eq_of_heq (hLeft.trans (hId.symm.trans hRight.symm))
    naturality_comp := fun f g => by
      exact triAssocNaturalityComp_eq a b c d f g }

set_option backward.isDefEq.respectTransparency false in
set_option linter.style.haveILetI false in
private theorem triAssocInvNaturality_eq (a b c d : B)
    {X Y : TricategoryStruct.Hom₃ B a b c d} (f : X ⟶ Y) :
    letI := toTricategoryStruct B;
    ((f.1 ▷ₖ (X.2.1 ≫ X.2.2)) ≫
        (Y.1 ◁ₖ ((f.2.1 ▷ₖ X.2.2) ≫ (Y.2.1 ◁ₖ f.2.2)))) ≫
        eqToHom (Category.assoc Y.1 Y.2.1 Y.2.2).symm =
      eqToHom (Category.assoc X.1 X.2.1 X.2.2).symm ≫
        ((((f.1 ▷ₖ X.2.1) ≫ (Y.1 ◁ₖ f.2.1)) ▷ₖ X.2.2) ≫
          ((Y.1 ≫ Y.2.1) ◁ₖ f.2.2)) := by
  letI := toTricategoryStruct B
  change (TricategoryStruct.compR a b c d).map f ≫
      eqToHom (Category.assoc Y.1 Y.2.1 Y.2.2).symm =
    eqToHom (Category.assoc X.1 X.2.1 X.2.2).symm ≫
      (TricategoryStruct.compL a b c d).map f
  simpa only [eqToIso.inv] using (Iso.conj_sq
    (eqToIso (Category.assoc Y.1 Y.2.1 Y.2.2))
    (eqToIso (Category.assoc X.1 X.2.1 X.2.2))
    ((TricategoryStruct.compL a b c d).map f)
    ((TricategoryStruct.compR a b c d).map f)
    (triAssocNaturality_eq a b c d f)).symm

set_option backward.isDefEq.respectTransparency false in
set_option linter.style.haveILetI false in
private theorem triAssocInvNaturalityComp_eq (a b c d : B)
    {X Y Z : TricategoryStruct.Hom₃ B a b c d}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    letI := toTricategoryStruct B;
    let appX := eqToHom (Category.assoc X.1 X.2.1 X.2.2).symm;
    let appY := eqToHom (Category.assoc Y.1 Y.2.1 Y.2.2).symm;
    let appZ := eqToHom (Category.assoc Z.1 Z.2.1 Z.2.2).symm;
    eqToHom (triAssocInvNaturality_eq a b c d (f ≫ g)) ≫
        appX ◁ ((TricategoryStruct.compL a b c d).mapComp f g).hom =
      ((TricategoryStruct.compR a b c d).mapComp f g).hom ▷ appZ ≫
        (α_ ((TricategoryStruct.compR a b c d).map f)
          ((TricategoryStruct.compR a b c d).map g) appZ).hom ≫
        (TricategoryStruct.compR a b c d).map f ◁
          eqToHom (triAssocInvNaturality_eq a b c d g) ≫
        (α_ ((TricategoryStruct.compR a b c d).map f) appY
          ((TricategoryStruct.compL a b c d).map g)).inv ≫
        eqToHom (triAssocInvNaturality_eq a b c d f) ▷
          (TricategoryStruct.compL a b c d).map g ≫
        (α_ appX ((TricategoryStruct.compL a b c d).map f)
          ((TricategoryStruct.compL a b c d).map g)).hom := by
  letI := toTricategoryStruct B
  let mapL := ((TricategoryStruct.compR a b c d).mapComp f g).hom
  let mapR := ((TricategoryStruct.compL a b c d).mapComp f g).hom
  change eqToHom (triAssocInvNaturality_eq a b c d (f ≫ g)) ≫
      eqToHom (Category.assoc X.1 X.2.1 X.2.2).symm ◁ mapR =
    mapL ▷ eqToHom (Category.assoc Z.1 Z.2.1 Z.2.2).symm ≫ _
  simp only [Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    Bicategory.whiskerLeft_eqToHom, Bicategory.eqToHom_whiskerRight,
    eqToHom_trans]
  have hMap : HEq mapL mapR := (triAssocMapComp_heq a b c d f g).symm
  exact eq_of_heq ((eqToHom_comp_heq ..).trans
    ((Bicategory.eqToHom_whiskerLeft_HEq _ _).trans
      (hMap.symm.trans
        ((Bicategory.whiskerRight_eqToHom_HEq _ _).symm.trans (comp_eqToHom_heq ..).symm))))


/-- Inverse associativity comparison: strict outer associativity in the reverse
direction, with naturality from the same Gray whiskering laws. -/
noncomputable def associatorInv (a b c d : B) :
    letI := toTricategoryStruct B;
    Pseudofunctor.StrongTrans (TricategoryStruct.compR a b c d)
      (TricategoryStruct.compL a b c d) :=
  letI := toTricategoryStruct B;
  { app := fun X => eqToHom (Category.assoc X.1 X.2.1 X.2.2).symm
    naturality := fun u => eqToIso (show
      ((u.1 ▷ₖ (_ ≫ _)) ≫ (_ ◁ₖ ((u.2.1 ▷ₖ _) ≫ (_ ◁ₖ u.2.2)))) ≫
        eqToHom (Category.assoc _ _ _).symm =
      eqToHom (Category.assoc _ _ _).symm ≫
        ((((u.1 ▷ₖ _ ) ≫ (_ ◁ₖ u.2.1)) ▷ₖ _ ) ≫ ((_ ≫ _) ◁ₖ u.2.2)) from by
      exact triAssocInvNaturality_eq a b c d u)
    naturality_naturality := fun {X Y} {f g} Γ => by
      have hMap := triAssocMap₂_heq a b c d Γ
      have hLeft : HEq
          ((TricategoryStruct.compR a b c d).map₂ Γ ▷
            eqToHom (Category.assoc Y.1 Y.2.1 Y.2.2).symm)
          ((TricategoryStruct.compR a b c d).map₂ Γ) :=
        Bicategory.whiskerRight_eqToHom_HEq _ _
      have hRight : HEq
          (eqToHom (Category.assoc X.1 X.2.1 X.2.2).symm ◁
            (TricategoryStruct.compL a b c d).map₂ Γ)
          ((TricategoryStruct.compL a b c d).map₂ Γ) :=
        Bicategory.eqToHom_whiskerLeft_HEq _ _
      have hCore := hLeft.trans hMap.symm |>.trans hRight.symm
      exact eqToHom_square_of_heq
        (triAssocInvNaturality_eq a b c d f)
        (triAssocInvNaturality_eq a b c d g) hCore
    naturality_id := fun X => by
      let app := eqToHom (Category.assoc X.1 X.2.1 X.2.2).symm
      let mapL := ((TricategoryStruct.compR a b c d).mapId X).hom
      let mapR := ((TricategoryStruct.compL a b c d).mapId X).hom
      change eqToHom (triAssocInvNaturality_eq a b c d (𝟙 X)) ≫ app ◁ mapR =
        mapL ▷ app ≫ (λ_ app).hom ≫ (ρ_ app).inv
      have hMapL := triAssocCompRMapId_heq a b c d X
      have hMapR := triAssocCompLMapId_heq a b c d X
      have hLeft : HEq (eqToHom (triAssocInvNaturality_eq a b c d (𝟙 X)) ≫
          app ◁ mapR) (𝟙 ((TricategoryStruct.compL a b c d).map (𝟙 X))) :=
        (eqToHom_comp_heq ..).trans
          ((Bicategory.eqToHom_whiskerLeft_HEq _ _).trans hMapR)
      have hFirst : HEq (mapL ▷ app) mapL := Bicategory.whiskerRight_eqToHom_HEq _ _
      have hStrip : HEq (mapL ▷ app ≫ (λ_ app).hom ≫ (ρ_ app).inv)
          (mapL ▷ app) := by
        simp only [Bicategory.Strict.leftUnitor_eqToIso,
          Bicategory.Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv]
        exact (heq_of_eq (Category.assoc _ _ _).symm).trans
          ((comp_eqToHom_heq ..).trans (comp_eqToHom_heq ..))
      have hRight : HEq (mapL ▷ app ≫ (λ_ app).hom ≫ (ρ_ app).inv)
          (𝟙 ((TricategoryStruct.compR a b c d).map (𝟙 X))) :=
        hStrip.trans (hFirst.trans hMapL)
      have hId := id₂_heq_full (D := (a ⟶ d))
        (Category.assoc X.1 X.2.1 X.2.2).symm
        (Category.assoc X.1 X.2.1 X.2.2).symm
        (triAssocMap_heq a b c d (𝟙 X)).symm
      exact eq_of_heq (hLeft.trans (hId.symm.trans hRight.symm))
    naturality_comp := fun f g => by
      exact triAssocInvNaturalityComp_eq a b c d f g }

set_option backward.isDefEq.respectTransparency false in
set_option linter.style.haveILetI false in
private theorem triAssocUnitApp_eq (a b c d : B)
    (X : TricategoryStruct.Hom₃ B a b c d) :
    letI := toTricategoryStruct B;
    (Pseudofunctor.StrongTrans.id (TricategoryStruct.compL a b c d)).app X =
      (Pseudofunctor.StrongTrans.vcomp (associatorHom a b c d)
        (associatorInv a b c d)).app X := by
  letI := toTricategoryStruct B
  change 𝟙 ((X.1 ≫ X.2.1) ≫ X.2.2) =
    eqToHom (Category.assoc X.1 X.2.1 X.2.2) ≫
      eqToHom (Category.assoc X.1 X.2.1 X.2.2).symm
  exact (eqToIso (Category.assoc X.1 X.2.1 X.2.2)).hom_inv_id.symm

set_option backward.isDefEq.respectTransparency false in
set_option linter.style.haveILetI false in
private theorem triAssocCounitApp_eq (a b c d : B)
    (X : TricategoryStruct.Hom₃ B a b c d) :
    letI := toTricategoryStruct B;
    (Pseudofunctor.StrongTrans.vcomp (associatorInv a b c d)
      (associatorHom a b c d)).app X =
        (Pseudofunctor.StrongTrans.id (TricategoryStruct.compR a b c d)).app X := by
  letI := toTricategoryStruct B
  change eqToHom (Category.assoc X.1 X.2.1 X.2.2).symm ≫
    eqToHom (Category.assoc X.1 X.2.1 X.2.2) = 𝟙 (X.1 ≫ (X.2.1 ≫ X.2.2))
  exact (eqToIso (Category.assoc X.1 X.2.1 X.2.2)).inv_hom_id

set_option backward.isDefEq.respectTransparency false in
set_option linter.style.haveILetI false in
private theorem triAssocUnitNaturality_eq (a b c d : B)
    {X Y : TricategoryStruct.Hom₃ B a b c d} (f : X ⟶ Y) :
    letI := toTricategoryStruct B;
    (TricategoryStruct.compL a b c d).map f ◁
        eqToHom (triAssocUnitApp_eq a b c d Y) ≫
          ((Pseudofunctor.StrongTrans.vcomp (associatorHom a b c d)
            (associatorInv a b c d)).naturality f).hom =
      ((Pseudofunctor.StrongTrans.id (TricategoryStruct.compL a b c d)).naturality f).hom ≫
        eqToHom (triAssocUnitApp_eq a b c d X) ▷
          (TricategoryStruct.compL a b c d).map f := by
  letI := toTricategoryStruct B
  change (TricategoryStruct.compL a b c d).map f ◁
        eqToHom (triAssocUnitApp_eq a b c d Y) ≫
      (α_ ((TricategoryStruct.compL a b c d).map f)
        (eqToHom (Category.assoc Y.1 Y.2.1 Y.2.2))
        (eqToHom (Category.assoc Y.1 Y.2.1 Y.2.2).symm)).inv ≫
      eqToHom (triAssocNaturality_eq a b c d f) ▷
        eqToHom (Category.assoc Y.1 Y.2.1 Y.2.2).symm ≫
      (α_ (eqToHom (Category.assoc X.1 X.2.1 X.2.2))
        ((TricategoryStruct.compR a b c d).map f)
        (eqToHom (Category.assoc Y.1 Y.2.1 Y.2.2).symm)).hom ≫
      eqToHom (Category.assoc X.1 X.2.1 X.2.2) ◁
        eqToHom (triAssocInvNaturality_eq a b c d f) ≫
      (α_ (eqToHom (Category.assoc X.1 X.2.1 X.2.2))
        (eqToHom (Category.assoc X.1 X.2.1 X.2.2).symm)
        ((TricategoryStruct.compL a b c d).map f)).inv =
    ((ρ_ ((TricategoryStruct.compL a b c d).map f)).hom ≫
      (λ_ ((TricategoryStruct.compL a b c d).map f)).inv) ≫
      eqToHom (triAssocUnitApp_eq a b c d X) ▷
        (TricategoryStruct.compL a b c d).map f
  simp only [Bicategory.Strict.associator_eqToIso,
    Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
    eqToIso.hom, eqToIso.inv, Bicategory.whiskerLeft_eqToHom,
    Bicategory.eqToHom_whiskerRight, eqToHom_trans]

set_option backward.isDefEq.respectTransparency false in
set_option linter.style.haveILetI false in
private theorem triAssocCounitNaturality_eq (a b c d : B)
    {X Y : TricategoryStruct.Hom₃ B a b c d} (f : X ⟶ Y) :
    letI := toTricategoryStruct B;
    (TricategoryStruct.compR a b c d).map f ◁
        eqToHom (triAssocCounitApp_eq a b c d Y) ≫
          ((Pseudofunctor.StrongTrans.id (TricategoryStruct.compR a b c d)).naturality f).hom =
      ((Pseudofunctor.StrongTrans.vcomp (associatorInv a b c d)
        (associatorHom a b c d)).naturality f).hom ≫
          eqToHom (triAssocCounitApp_eq a b c d X) ▷
            (TricategoryStruct.compR a b c d).map f := by
  letI := toTricategoryStruct B
  change (TricategoryStruct.compR a b c d).map f ◁
        eqToHom (triAssocCounitApp_eq a b c d Y) ≫
      ((ρ_ ((TricategoryStruct.compR a b c d).map f)).hom ≫
        (λ_ ((TricategoryStruct.compR a b c d).map f)).inv) =
    ((α_ ((TricategoryStruct.compR a b c d).map f)
        (eqToHom (Category.assoc Y.1 Y.2.1 Y.2.2).symm)
        (eqToHom (Category.assoc Y.1 Y.2.1 Y.2.2))).inv ≫
      eqToHom (triAssocInvNaturality_eq a b c d f) ▷
        eqToHom (Category.assoc Y.1 Y.2.1 Y.2.2) ≫
      (α_ (eqToHom (Category.assoc X.1 X.2.1 X.2.2).symm)
        ((TricategoryStruct.compL a b c d).map f)
        (eqToHom (Category.assoc Y.1 Y.2.1 Y.2.2))).hom ≫
      eqToHom (Category.assoc X.1 X.2.1 X.2.2).symm ◁
        eqToHom (triAssocNaturality_eq a b c d f) ≫
      (α_ (eqToHom (Category.assoc X.1 X.2.1 X.2.2).symm)
        (eqToHom (Category.assoc X.1 X.2.1 X.2.2))
        ((TricategoryStruct.compR a b c d).map f)).inv) ≫
      eqToHom (triAssocCounitApp_eq a b c d X) ▷
        (TricategoryStruct.compR a b c d).map f
  simp only [Bicategory.Strict.associator_eqToIso,
    Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
    eqToIso.hom, eqToIso.inv, Bicategory.whiskerLeft_eqToHom,
    Bicategory.eqToHom_whiskerRight, eqToHom_trans]

/-- Associator equivalence for a Gray-category, under the locally
installed `toTricategoryStruct`. Hom/inverse are the named `associatorHom`/
`associatorInv` above; unit/counit are strict `eqToIso` transports discharged by
Gray whiskering unit laws, packaged with `mkOfAdjointifyCounit` and bundled
by `toTricategoryData`. -/
noncomputable def associatorEquivalence (a b c d : B) :
    letI := toTricategoryStruct B;
    Bicategory.Equivalence (TricategoryStruct.compL a b c d)
      (TricategoryStruct.compR a b c d) :=
  letI := toTricategoryStruct B;
  Bicategory.Equivalence.mkOfAdjointifyCounit
    (show 𝟙 _ ≅ associatorHom a b c d ≫ associatorInv a b c d from
      Pseudofunctor.StrongTrans.isoMk (fun X => eqToIso (by exact triAssocUnitApp_eq a b c d X)) (by
        intro X Y f
        exact triAssocUnitNaturality_eq a b c d f))
    (show associatorInv a b c d ≫ associatorHom a b c d ≅ 𝟙 _ from
      Pseudofunctor.StrongTrans.isoMk
        (fun X => eqToIso (by exact triAssocCounitApp_eq a b c d X)) (by
        intro X Y f
        exact triAssocCounitNaturality_eq a b c d f))

set_option backward.isDefEq.respectTransparency false in
set_option linter.style.haveILetI false in
private theorem triLeftUnitorMap_eq (a b : B) {X Y : a ⟶ b} (f : X ⟶ Y) :
    letI := toTricategoryStruct B;
    (TricategoryStruct.unitL a b).map f =
      eqToHom (Category.id_comp X) ≫ f ≫ eqToHom (Category.id_comp Y).symm := by
  letI := toTricategoryStruct B
  change ((𝟙 (𝟙 a) ▷ₖ X) ≫ (𝟙 a ◁ₖ f)) = _
  simp only [whiskerR_id₂, Bicategory.Strict.id_comp, id_whiskerL]

set_option backward.isDefEq.respectTransparency false in
set_option linter.style.haveILetI false in
private theorem triLeftUnitorMap_heq (a b : B) {X Y : a ⟶ b} (f : X ⟶ Y) :
    letI := toTricategoryStruct B;
    HEq ((TricategoryStruct.unitL a b).map f) f := by
  letI := toTricategoryStruct B
  rw [triLeftUnitorMap_eq]
  exact (eqToHom_comp_heq ..).trans (comp_eqToHom_heq ..)

set_option backward.isDefEq.respectTransparency false in
set_option linter.style.haveILetI false in
private theorem triLeftUnitorMap₂_heq (a b : B)
    {X Y : a ⟶ b} {f g : X ⟶ Y} (Γ : f ⟶ g) :
    letI := toTricategoryStruct B;
    HEq ((TricategoryStruct.unitL a b).map₂ Γ) Γ := by
  letI := toTricategoryStruct B
  have hGray : HEq (𝟙 a ◁₃ₖ Γ) Γ := by
    rw [id₁_whiskerL₃]
    exact (eqToHom_comp_heq ..).trans ((comp_eqToHom_heq ..).trans
      ((Bicategory.eqToHom_whiskerLeft_HEq _ _).trans (Bicategory.whiskerRight_eqToHom_HEq _ _)))
  change HEq (((𝟙 (𝟙 (𝟙 a)) ▷₃ₖ X) ▷ (𝟙 a ◁ₖ f)) ≫
    ((𝟙 (𝟙 a) ▷ₖ X) ◁ (𝟙 a ◁₃ₖ Γ))) Γ
  simp only [whiskerR₃_id, id_whiskerRight, Category.id_comp]
  rw [whiskerR_id₂]
  exact (Bicategory.eqToHom_whiskerLeft_HEq rfl _).trans hGray

set_option backward.isDefEq.respectTransparency false in
set_option linter.style.haveILetI false in
private theorem triLeftUnitorMapId_heq (a b : B) (X : a ⟶ b) :
    letI := toTricategoryStruct B;
    HEq ((TricategoryStruct.unitL a b).mapId X).hom
      (𝟙 ((TricategoryStruct.unitL a b).map (𝟙 X))) := by
  letI := toTricategoryStruct B
  have hComp : HasEqMapId (compPseudofunctor a a b) := fun p =>
    ⟨triCompMapId_eq p, rfl⟩
  have hSect : HasEqMapId
      (Bicategory.Prod.sectR (𝟙 a) (a ⟶ b)).toPseudofunctor := fun _ => ⟨rfl, rfl⟩
  have hUnit := hasEqMapId_comp hSect hComp
  rcases hUnit X with ⟨p, hp⟩
  change HEq
    (((Bicategory.Prod.sectR (𝟙 a) (a ⟶ b)).toPseudofunctor.comp
      (compPseudofunctor a a b)).mapId X).hom
    (𝟙 (((Bicategory.Prod.sectR (𝟙 a) (a ⟶ b)).toPseudofunctor.comp
      (compPseudofunctor a a b)).map (𝟙 X)))
  exact (heq_of_eq (congrArg Iso.hom hp)).trans (eqToHom_heq_id_dom _ _ p)

set_option backward.isDefEq.respectTransparency false in
set_option linter.style.haveILetI false in
private theorem triLeftUnitorNaturality_eq (a b : B) {X Y : a ⟶ b} (f : X ⟶ Y) :
    letI := toTricategoryStruct B;
    (TricategoryStruct.unitL a b).map f ≫ eqToHom (Category.id_comp Y) =
      eqToHom (Category.id_comp X) ≫ f := by
  letI := toTricategoryStruct B
  exact eqToHom_square_of_heq (Category.id_comp X) (Category.id_comp Y)
    (triLeftUnitorMap_heq a b f)

private theorem tensoratorIdLeftSource_eq
    {a b c : B} (h : a ⟶ b) {X Y : b ⟶ c} (f : X ⟶ Y) :
    ((𝟙 h ▷ₖ X) ≫ (h ◁ₖ f)) = ((h ◁ₖ f) ≫ (𝟙 h ▷ₖ Y)) := by
  simp only [whiskerR_id₂, Bicategory.Strict.id_comp, Bicategory.Strict.comp_id]

private theorem tensoratorIdLeft_hom_eq
    {a b c : B} (h : a ⟶ b) {X Y : b ⟶ c} (f : X ⟶ Y) :
    (GrayCategory.tensorator (𝟙 h) f).hom = eqToHom (tensoratorIdLeftSource_eq h f) := by
  rw [GrayCategory.tensorator_id_left]
  simp only [bicategoricalComp, BicategoricalCoherence.left_iso,
    BicategoricalCoherence.right'_iso, BicategoricalCoherence.refl_iso,
    Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Bicategory.Strict.leftUnitor_eqToIso,
    Bicategory.Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv,
    Bicategory.eqToHom_whiskerRight, Bicategory.whiskerLeft_eqToHom,
    Category.id_comp, eqToHom_trans]

set_option backward.isDefEq.respectTransparency false in
set_option linter.style.haveILetI false in
private theorem triLeftUnitorMapCompSource_eq (a b : B)
    {X Y Z : a ⟶ b} (f : X ⟶ Y) (g : Y ⟶ Z) :
    letI := toTricategoryStruct B;
    (TricategoryStruct.unitL a b).map (f ≫ g) =
      (TricategoryStruct.unitL a b).map f ≫ (TricategoryStruct.unitL a b).map g := by
  letI := toTricategoryStruct B
  change ((𝟙 (𝟙 a) ▷ₖ X) ≫ (𝟙 a ◁ₖ (f ≫ g))) =
    ((𝟙 (𝟙 a) ▷ₖ X) ≫ (𝟙 a ◁ₖ f)) ≫
      ((𝟙 (𝟙 a) ▷ₖ Y) ≫ (𝟙 a ◁ₖ g))
  simp only [whiskerR_id₂, Bicategory.Strict.id_comp, whiskerL_comp₂]

set_option backward.isDefEq.respectTransparency false in
private theorem triCompMapCompLeftIdSource_eq (a b : B)
    {X Y Z : a ⟶ b} (f : X ⟶ Y) (g : Y ⟶ Z) :
    let f₀ : ((𝟙 a, X) : (a ⟶ a) × (a ⟶ b)) ⟶ (𝟙 a, Y) := (𝟙 (𝟙 a), f);
    let g₀ : ((𝟙 a, Y) : (a ⟶ a) × (a ⟶ b)) ⟶ (𝟙 a, Z) := (𝟙 (𝟙 a), g);
    triCompMap (f₀ ≫ g₀) = triCompMap f₀ ≫ triCompMap g₀ := by
  dsimp only
  change (((𝟙 (𝟙 a) ≫ 𝟙 (𝟙 a)) ▷ₖ X) ≫ (𝟙 a ◁ₖ (f ≫ g))) =
    ((𝟙 (𝟙 a) ▷ₖ X) ≫ (𝟙 a ◁ₖ f)) ≫
      ((𝟙 (𝟙 a) ▷ₖ Y) ≫ (𝟙 a ◁ₖ g))
  simp only [Bicategory.Strict.id_comp, whiskerR_id₂, whiskerL_comp₂]

set_option backward.isDefEq.respectTransparency false in
private theorem triCompMapCompLeftId_hom_eq (a b : B)
    {X Y Z : a ⟶ b} (f : X ⟶ Y) (g : Y ⟶ Z) :
    let f₀ : ((𝟙 a, X) : (a ⟶ a) × (a ⟶ b)) ⟶ (𝟙 a, Y) := (𝟙 (𝟙 a), f);
    let g₀ : ((𝟙 a, Y) : (a ⟶ a) × (a ⟶ b)) ⟶ (𝟙 a, Z) := (𝟙 (𝟙 a), g);
    ((compPseudofunctor a a b).mapComp f₀ g₀).hom =
      eqToHom (triCompMapCompLeftIdSource_eq a b f g) := by
  dsimp only
  simp only [compPseudofunctor, Iso.trans_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.symm_hom, tensoratorIdLeft_hom_eq,
    Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    Bicategory.whiskerLeft_eqToHom, Bicategory.eqToHom_whiskerRight,
    eqToHom_trans]

set_option backward.isDefEq.respectTransparency false in
set_option linter.style.haveILetI false in
private theorem triLeftUnitorMapComp_hom_eq (a b : B)
    {X Y Z : a ⟶ b} (f : X ⟶ Y) (g : Y ⟶ Z) :
    letI := toTricategoryStruct B;
    ((TricategoryStruct.unitL a b).mapComp f g).hom =
      eqToHom (triLeftUnitorMapCompSource_eq a b f g) := by
  letI := toTricategoryStruct B
  let S := (Bicategory.Prod.sectR (𝟙 a) (a ⟶ b)).toPseudofunctor
  let C := compPseudofunctor a a b
  have hSect : ∃ p : S.map (f ≫ g) = S.map f ≫ S.map g,
      S.mapComp f g = eqToIso p := by
    refine ⟨?_, ?_⟩
    · change ((𝟙 (𝟙 a), f ≫ g) : (𝟙 a, X) ⟶ (𝟙 a, Z)) =
        (𝟙 (𝟙 a) ≫ 𝟙 (𝟙 a), f ≫ g)
      exact congrArg₂ Prod.mk (Bicategory.Strict.comp_id (𝟙 (𝟙 a))).symm rfl
    · change Iso.prod (ρ_ (𝟙 (𝟙 a))).symm (Iso.refl (f ≫ g)) = eqToIso _
      rw [Bicategory.Strict.rightUnitor_eqToIso]
      exact isoProd_eqToIso (Bicategory.Strict.comp_id (𝟙 (𝟙 a))).symm rfl
  rcases hSect with ⟨p, hp⟩
  have hRaw : (C.mapComp (S.map f) (S.map g)).hom =
      eqToHom (triCompMapCompLeftIdSource_eq a b f g) :=
    triCompMapCompLeftId_hom_eq a b f g
  change (C.map₂Iso (S.mapComp f g) ≪≫ C.mapComp (S.map f) (S.map g)).hom = _
  rw [hp, PrelaxFunctor.map₂Iso_eqToIso, Iso.trans_hom, hRaw]
  simp only [eqToIso.hom, eqToHom_trans]

set_option backward.isDefEq.respectTransparency false in
set_option linter.style.haveILetI false in
private theorem triLeftUnitorNaturalityComp_eq (a b : B)
    {X Y Z : a ⟶ b} (f : X ⟶ Y) (g : Y ⟶ Z) :
    letI := toTricategoryStruct B;
    let appX := eqToHom (Category.id_comp X);
    let appY := eqToHom (Category.id_comp Y);
    let appZ := eqToHom (Category.id_comp Z);
    eqToHom (triLeftUnitorNaturality_eq a b (f ≫ g)) ≫
        appX ◁ ((Pseudofunctor.id (a ⟶ b)).mapComp f g).hom =
      ((TricategoryStruct.unitL a b).mapComp f g).hom ▷ appZ ≫
        (α_ ((TricategoryStruct.unitL a b).map f)
          ((TricategoryStruct.unitL a b).map g) appZ).hom ≫
        (TricategoryStruct.unitL a b).map f ◁
          eqToHom (triLeftUnitorNaturality_eq a b g) ≫
        (α_ ((TricategoryStruct.unitL a b).map f) appY g).inv ≫
        eqToHom (triLeftUnitorNaturality_eq a b f) ▷ g ≫
        (α_ appX f g).hom := by
  letI := toTricategoryStruct B
  dsimp only
  simp only [triLeftUnitorMapComp_hom_eq, Pseudofunctor.id_mapComp, Iso.refl_hom,
    Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    Bicategory.eqToHom_whiskerRight, Bicategory.whiskerLeft_eqToHom,
    whiskerLeft_id, Category.comp_id, eqToHom_trans]

/-- Forward strict left-unit comparison over the actual Gray unit pseudofunctor. -/
noncomputable def leftUnitorHom (a b : B) :
    letI := toTricategoryStruct B;
    Pseudofunctor.StrongTrans (TricategoryStruct.unitL a b)
      (Pseudofunctor.id (a ⟶ b)) :=
  letI := toTricategoryStruct B;
  { app := fun X => eqToHom (Category.id_comp X)
    naturality := fun f => eqToIso (by exact triLeftUnitorNaturality_eq a b f)
    naturality_naturality := fun {X Y} {f g} Γ => by
      have hLeft : HEq
          ((TricategoryStruct.unitL a b).map₂ Γ ▷ eqToHom (Category.id_comp Y))
          ((TricategoryStruct.unitL a b).map₂ Γ) := Bicategory.whiskerRight_eqToHom_HEq _ _
      have hRight : HEq (eqToHom (Category.id_comp X) ◁ Γ) Γ :=
        Bicategory.eqToHom_whiskerLeft_HEq _ _
      have hCore := hLeft.trans (triLeftUnitorMap₂_heq a b Γ) |>.trans hRight.symm
      exact eqToHom_square_of_heq
        (triLeftUnitorNaturality_eq a b f) (triLeftUnitorNaturality_eq a b g) hCore
    naturality_id := fun X => by
      let app := eqToHom (Category.id_comp X)
      let mapL := ((TricategoryStruct.unitL a b).mapId X).hom
      let mapR := ((Pseudofunctor.id (a ⟶ b)).mapId X).hom
      change eqToHom (triLeftUnitorNaturality_eq a b (𝟙 X)) ≫ app ◁ mapR =
        mapL ▷ app ≫ (λ_ app).hom ≫ (ρ_ app).inv
      have hMapL := triLeftUnitorMapId_heq a b X
      have hMapR : HEq mapR (𝟙 ((Pseudofunctor.id (a ⟶ b)).map (𝟙 X))) := HEq.rfl
      have hLeft : HEq
          (eqToHom (triLeftUnitorNaturality_eq a b (𝟙 X)) ≫ app ◁ mapR)
          (𝟙 ((Pseudofunctor.id (a ⟶ b)).map (𝟙 X))) :=
        (eqToHom_comp_heq ..).trans ((Bicategory.eqToHom_whiskerLeft_HEq _ _).trans hMapR)
      have hFirst : HEq (mapL ▷ app) mapL := Bicategory.whiskerRight_eqToHom_HEq _ _
      have hStrip : HEq (mapL ▷ app ≫ (λ_ app).hom ≫ (ρ_ app).inv) (mapL ▷ app) := by
        simp only [Bicategory.Strict.leftUnitor_eqToIso,
          Bicategory.Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv]
        exact (heq_of_eq (Category.assoc _ _ _).symm).trans
          ((comp_eqToHom_heq ..).trans (comp_eqToHom_heq ..))
      have hRight : HEq (mapL ▷ app ≫ (λ_ app).hom ≫ (ρ_ app).inv)
          (𝟙 ((TricategoryStruct.unitL a b).map (𝟙 X))) :=
        hStrip.trans (hFirst.trans hMapL)
      have hId := id₂_heq_full (D := (a ⟶ b))
        (Category.id_comp X) (Category.id_comp X) (triLeftUnitorMap_heq a b (𝟙 X))
      exact eq_of_heq (hLeft.trans (hId.symm.trans hRight.symm))
    naturality_comp := fun f g => by
      exact triLeftUnitorNaturalityComp_eq a b f g }

set_option backward.isDefEq.respectTransparency false in
set_option linter.style.haveILetI false in
private theorem triLeftUnitorInvNaturality_eq (a b : B) {X Y : a ⟶ b} (f : X ⟶ Y) :
    letI := toTricategoryStruct B;
    f ≫ eqToHom (Category.id_comp Y).symm =
      eqToHom (Category.id_comp X).symm ≫ (TricategoryStruct.unitL a b).map f := by
  letI := toTricategoryStruct B
  simpa only [eqToIso.inv] using (Iso.conj_sq
    (eqToIso (Category.id_comp Y)) (eqToIso (Category.id_comp X))
    ((TricategoryStruct.unitL a b).map f) f
    (triLeftUnitorNaturality_eq a b f)).symm

set_option backward.isDefEq.respectTransparency false in
set_option linter.style.haveILetI false in
private theorem triLeftUnitorInvNaturalityComp_eq (a b : B)
    {X Y Z : a ⟶ b} (f : X ⟶ Y) (g : Y ⟶ Z) :
    letI := toTricategoryStruct B;
    let appX := eqToHom (Category.id_comp X).symm;
    let appY := eqToHom (Category.id_comp Y).symm;
    let appZ := eqToHom (Category.id_comp Z).symm;
    eqToHom (triLeftUnitorInvNaturality_eq a b (f ≫ g)) ≫
        appX ◁ ((TricategoryStruct.unitL a b).mapComp f g).hom =
      ((Pseudofunctor.id (a ⟶ b)).mapComp f g).hom ▷ appZ ≫
        (α_ f g appZ).hom ≫
        f ◁ eqToHom (triLeftUnitorInvNaturality_eq a b g) ≫
        (α_ f appY ((TricategoryStruct.unitL a b).map g)).inv ≫
        eqToHom (triLeftUnitorInvNaturality_eq a b f) ▷
          (TricategoryStruct.unitL a b).map g ≫
        (α_ appX ((TricategoryStruct.unitL a b).map f)
          ((TricategoryStruct.unitL a b).map g)).hom := by
  letI := toTricategoryStruct B
  dsimp only
  let tail : ((f ≫ g) ≫ eqToHom (Category.id_comp Z).symm) ⟶
      eqToHom (Category.id_comp X).symm ≫
        ((TricategoryStruct.unitL a b).map f ≫ (TricategoryStruct.unitL a b).map g) :=
    (α_ f g (eqToHom (Category.id_comp Z).symm)).hom ≫
      f ◁ eqToHom (triLeftUnitorInvNaturality_eq a b g) ≫
      (α_ f (eqToHom (Category.id_comp Y).symm)
        ((TricategoryStruct.unitL a b).map g)).inv ≫
      eqToHom (triLeftUnitorInvNaturality_eq a b f) ▷
        (TricategoryStruct.unitL a b).map g ≫
      (α_ (eqToHom (Category.id_comp X).symm)
        ((TricategoryStruct.unitL a b).map f)
        ((TricategoryStruct.unitL a b).map g)).hom
  have hFirst :
      ((Pseudofunctor.id (a ⟶ b)).mapComp f g).hom ▷
          eqToHom (Category.id_comp Z).symm =
        𝟙 ((f ≫ g) ≫ eqToHom (Category.id_comp Z).symm) :=
    id_whiskerRight (f ≫ g) _
  have hIdComp :
      (((Pseudofunctor.id (a ⟶ b)).mapComp f g).hom ▷
          eqToHom (Category.id_comp Z).symm) ≫ tail = tail :=
    (congrArg (fun z => z ≫ tail) hFirst).trans (Category.id_comp tail)
  change eqToHom (triLeftUnitorInvNaturality_eq a b (f ≫ g)) ≫
      eqToHom (Category.id_comp X).symm ◁ ((TricategoryStruct.unitL a b).mapComp f g).hom =
    (((Pseudofunctor.id (a ⟶ b)).mapComp f g).hom ▷
      eqToHom (Category.id_comp Z).symm) ≫ tail
  rw [hIdComp]
  dsimp only [tail]
  simp only [triLeftUnitorMapComp_hom_eq,
    Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    Bicategory.eqToHom_whiskerRight, Bicategory.whiskerLeft_eqToHom,
    eqToHom_trans]

/-- Inverse strict left-unit comparison, using the same actual unit pseudofunctor. -/
noncomputable def leftUnitorInv (a b : B) :
    letI := toTricategoryStruct B;
    Pseudofunctor.StrongTrans (Pseudofunctor.id (a ⟶ b))
      (TricategoryStruct.unitL a b) :=
  letI := toTricategoryStruct B;
  { app := fun X => eqToHom (Category.id_comp X).symm
    naturality := fun f => eqToIso (by exact triLeftUnitorInvNaturality_eq a b f)
    naturality_naturality := fun {X Y} {f g} Γ => by
      have hLeft : HEq (Γ ▷ eqToHom (Category.id_comp Y).symm) Γ :=
        Bicategory.whiskerRight_eqToHom_HEq _ _
      have hRight : HEq
          (eqToHom (Category.id_comp X).symm ◁ (TricategoryStruct.unitL a b).map₂ Γ)
          ((TricategoryStruct.unitL a b).map₂ Γ) := Bicategory.eqToHom_whiskerLeft_HEq _ _
      have hCore := hLeft.trans (triLeftUnitorMap₂_heq a b Γ).symm |>.trans hRight.symm
      exact eqToHom_square_of_heq
        (triLeftUnitorInvNaturality_eq a b f) (triLeftUnitorInvNaturality_eq a b g) hCore
    naturality_id := fun X => by
      let app := eqToHom (Category.id_comp X).symm
      let mapL := ((Pseudofunctor.id (a ⟶ b)).mapId X).hom
      let mapR := ((TricategoryStruct.unitL a b).mapId X).hom
      change eqToHom (triLeftUnitorInvNaturality_eq a b (𝟙 X)) ≫ app ◁ mapR =
        mapL ▷ app ≫ (λ_ app).hom ≫ (ρ_ app).inv
      have hMapL : HEq mapL (𝟙 ((Pseudofunctor.id (a ⟶ b)).map (𝟙 X))) := HEq.rfl
      have hMapR := triLeftUnitorMapId_heq a b X
      have hLeft : HEq
          (eqToHom (triLeftUnitorInvNaturality_eq a b (𝟙 X)) ≫ app ◁ mapR)
          (𝟙 ((TricategoryStruct.unitL a b).map (𝟙 X))) :=
        (eqToHom_comp_heq ..).trans ((Bicategory.eqToHom_whiskerLeft_HEq _ _).trans hMapR)
      have hFirst : HEq (mapL ▷ app) mapL := Bicategory.whiskerRight_eqToHom_HEq _ _
      have hStrip : HEq (mapL ▷ app ≫ (λ_ app).hom ≫ (ρ_ app).inv) (mapL ▷ app) := by
        simp only [Bicategory.Strict.leftUnitor_eqToIso,
          Bicategory.Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv]
        exact (heq_of_eq (Category.assoc _ _ _).symm).trans
          ((comp_eqToHom_heq ..).trans (comp_eqToHom_heq ..))
      have hRight : HEq (mapL ▷ app ≫ (λ_ app).hom ≫ (ρ_ app).inv)
          (𝟙 ((Pseudofunctor.id (a ⟶ b)).map (𝟙 X))) :=
        hStrip.trans (hFirst.trans hMapL)
      have hId := id₂_heq_full (D := (a ⟶ b))
        (Category.id_comp X).symm (Category.id_comp X).symm
        (triLeftUnitorMap_heq a b (𝟙 X)).symm
      exact eq_of_heq (hLeft.trans (hId.symm.trans hRight.symm))
    naturality_comp := fun f g => by
      exact triLeftUnitorInvNaturalityComp_eq a b f g }

set_option backward.isDefEq.respectTransparency false in
set_option linter.style.haveILetI false in
private theorem triLeftUnitorUnitApp_eq (a b : B)
    (X : a ⟶ b) :
    letI := toTricategoryStruct B;
    (Pseudofunctor.StrongTrans.id (TricategoryStruct.unitL a b)).app X =
      (Pseudofunctor.StrongTrans.vcomp (leftUnitorHom a b)
        (leftUnitorInv a b)).app X := by
  letI := toTricategoryStruct B
  change 𝟙 (𝟙 a ≫ X) =
    eqToHom (Category.id_comp X) ≫
      eqToHom (Category.id_comp X).symm
  exact (eqToIso (Category.id_comp X)).hom_inv_id.symm

set_option backward.isDefEq.respectTransparency false in
set_option linter.style.haveILetI false in
private theorem triLeftUnitorCounitApp_eq (a b : B)
    (X : a ⟶ b) :
    letI := toTricategoryStruct B;
    (Pseudofunctor.StrongTrans.vcomp (leftUnitorInv a b)
      (leftUnitorHom a b)).app X =
        (Pseudofunctor.StrongTrans.id (Pseudofunctor.id (a ⟶ b))).app X := by
  letI := toTricategoryStruct B
  change eqToHom (Category.id_comp X).symm ≫
    eqToHom (Category.id_comp X) = 𝟙 X
  exact (eqToIso (Category.id_comp X)).inv_hom_id

set_option backward.isDefEq.respectTransparency false in
set_option linter.style.haveILetI false in
private theorem triLeftUnitorUnitNaturality_eq (a b : B)
    {X Y : a ⟶ b} (f : X ⟶ Y) :
    letI := toTricategoryStruct B;
    (TricategoryStruct.unitL a b).map f ◁
        eqToHom (triLeftUnitorUnitApp_eq a b Y) ≫
          ((Pseudofunctor.StrongTrans.vcomp (leftUnitorHom a b)
            (leftUnitorInv a b)).naturality f).hom =
      ((Pseudofunctor.StrongTrans.id (TricategoryStruct.unitL a b)).naturality f).hom ≫
        eqToHom (triLeftUnitorUnitApp_eq a b X) ▷
          (TricategoryStruct.unitL a b).map f := by
  letI := toTricategoryStruct B
  change (TricategoryStruct.unitL a b).map f ◁
        eqToHom (triLeftUnitorUnitApp_eq a b Y) ≫
      (α_ ((TricategoryStruct.unitL a b).map f)
        (eqToHom (Category.id_comp Y))
        (eqToHom (Category.id_comp Y).symm)).inv ≫
      eqToHom (triLeftUnitorNaturality_eq a b f) ▷
        eqToHom (Category.id_comp Y).symm ≫
      (α_ (eqToHom (Category.id_comp X))
        ((Pseudofunctor.id (a ⟶ b)).map f)
        (eqToHom (Category.id_comp Y).symm)).hom ≫
      eqToHom (Category.id_comp X) ◁
        eqToHom (triLeftUnitorInvNaturality_eq a b f) ≫
      (α_ (eqToHom (Category.id_comp X))
        (eqToHom (Category.id_comp X).symm)
        ((TricategoryStruct.unitL a b).map f)).inv =
    ((ρ_ ((TricategoryStruct.unitL a b).map f)).hom ≫
      (λ_ ((TricategoryStruct.unitL a b).map f)).inv) ≫
      eqToHom (triLeftUnitorUnitApp_eq a b X) ▷
        (TricategoryStruct.unitL a b).map f
  simp only [Bicategory.Strict.associator_eqToIso,
    Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
    eqToIso.hom, eqToIso.inv, Bicategory.whiskerLeft_eqToHom,
    Bicategory.eqToHom_whiskerRight, eqToHom_trans]

set_option backward.isDefEq.respectTransparency false in
set_option linter.style.haveILetI false in
private theorem triLeftUnitorCounitNaturality_eq (a b : B)
    {X Y : a ⟶ b} (f : X ⟶ Y) :
    letI := toTricategoryStruct B;
    (Pseudofunctor.id (a ⟶ b)).map f ◁
        eqToHom (triLeftUnitorCounitApp_eq a b Y) ≫
          ((Pseudofunctor.StrongTrans.id (Pseudofunctor.id (a ⟶ b))).naturality f).hom =
      ((Pseudofunctor.StrongTrans.vcomp (leftUnitorInv a b)
        (leftUnitorHom a b)).naturality f).hom ≫
          eqToHom (triLeftUnitorCounitApp_eq a b X) ▷
            (Pseudofunctor.id (a ⟶ b)).map f := by
  letI := toTricategoryStruct B
  change (Pseudofunctor.id (a ⟶ b)).map f ◁
        eqToHom (triLeftUnitorCounitApp_eq a b Y) ≫
      ((ρ_ ((Pseudofunctor.id (a ⟶ b)).map f)).hom ≫
        (λ_ ((Pseudofunctor.id (a ⟶ b)).map f)).inv) =
    ((α_ ((Pseudofunctor.id (a ⟶ b)).map f)
        (eqToHom (Category.id_comp Y).symm)
        (eqToHom (Category.id_comp Y))).inv ≫
      eqToHom (triLeftUnitorInvNaturality_eq a b f) ▷
        eqToHom (Category.id_comp Y) ≫
      (α_ (eqToHom (Category.id_comp X).symm)
        ((TricategoryStruct.unitL a b).map f)
        (eqToHom (Category.id_comp Y))).hom ≫
      eqToHom (Category.id_comp X).symm ◁
        eqToHom (triLeftUnitorNaturality_eq a b f) ≫
      (α_ (eqToHom (Category.id_comp X).symm)
        (eqToHom (Category.id_comp X))
        ((Pseudofunctor.id (a ⟶ b)).map f)).inv) ≫
      eqToHom (triLeftUnitorCounitApp_eq a b X) ▷
        (Pseudofunctor.id (a ⟶ b)).map f
  simp only [Bicategory.Strict.associator_eqToIso,
    Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
    eqToIso.hom, eqToIso.inv, Bicategory.whiskerLeft_eqToHom,
    Bicategory.eqToHom_whiskerRight, eqToHom_trans]

/-- Left unitor equivalence for a Gray-category, under the locally
installed `toTricategoryStruct`, in the exact `TricategoryData` orientation
`unitL ≌ id`. Object components are strict outer `Category.id_comp`;
unit/counit are strict `eqToIso` transports discharged by Gray whiskering
unit laws and the tensorator unit law, packaged with `mkOfAdjointifyCounit`
mirroring `associatorEquivalence` and bundled by `toTricategoryData`. -/
noncomputable def leftUnitorEquivalence (a b : B) :
    letI := toTricategoryStruct B;
    Bicategory.Equivalence (TricategoryStruct.unitL a b)
      (Pseudofunctor.id (a ⟶ b)) :=
  letI := toTricategoryStruct B;
  Bicategory.Equivalence.mkOfAdjointifyCounit
    (show 𝟙 _ ≅ leftUnitorHom a b ≫ leftUnitorInv a b from
      Pseudofunctor.StrongTrans.isoMk
        (fun X => eqToIso (by exact triLeftUnitorUnitApp_eq a b X)) (by
          intro X Y f
          exact triLeftUnitorUnitNaturality_eq a b f))
    (show leftUnitorInv a b ≫ leftUnitorHom a b ≅ 𝟙 _ from
      Pseudofunctor.StrongTrans.isoMk
        (fun X => eqToIso (by exact triLeftUnitorCounitApp_eq a b X)) (by
          intro X Y f
          exact triLeftUnitorCounitNaturality_eq a b f))

set_option backward.isDefEq.respectTransparency false in
set_option linter.style.haveILetI false in
private theorem triRightUnitorMap_eq (a b : B) {X Y : a ⟶ b} (f : X ⟶ Y) :
    letI := toTricategoryStruct B;
    (TricategoryStruct.unitR a b).map f =
      eqToHom (Category.comp_id X) ≫ f ≫ eqToHom (Category.comp_id Y).symm := by
  letI := toTricategoryStruct B
  change ((f ▷ₖ 𝟙 b) ≫ (Y ◁ₖ 𝟙 (𝟙 b))) = _
  simp only [whiskerL_id₂, Bicategory.Strict.comp_id, whiskerR_id]

set_option backward.isDefEq.respectTransparency false in
set_option linter.style.haveILetI false in
private theorem triRightUnitorMap_heq (a b : B) {X Y : a ⟶ b} (f : X ⟶ Y) :
    letI := toTricategoryStruct B;
    HEq ((TricategoryStruct.unitR a b).map f) f := by
  letI := toTricategoryStruct B
  rw [triRightUnitorMap_eq]
  exact (eqToHom_comp_heq ..).trans (comp_eqToHom_heq ..)

set_option backward.isDefEq.respectTransparency false in
set_option linter.style.haveILetI false in
private theorem triRightUnitorMap₂_heq (a b : B)
    {X Y : a ⟶ b} {f g : X ⟶ Y} (Γ : f ⟶ g) :
    letI := toTricategoryStruct B;
    HEq ((TricategoryStruct.unitR a b).map₂ Γ) Γ := by
  letI := toTricategoryStruct B
  have hGray : HEq (Γ ▷₃ₖ 𝟙 b) Γ := by
    rw [whiskerR₃_id₁]
    exact (eqToHom_comp_heq ..).trans ((comp_eqToHom_heq ..).trans
      ((Bicategory.eqToHom_whiskerLeft_HEq _ _).trans (Bicategory.whiskerRight_eqToHom_HEq _ _)))
  change HEq (((Γ ▷₃ₖ 𝟙 b) ▷ (Y ◁ₖ 𝟙 (𝟙 b))) ≫
    ((g ▷ₖ 𝟙 b) ◁ (Y ◁₃ₖ 𝟙 (𝟙 (𝟙 b))))) Γ
  simp only [whiskerL₃_id, whiskerLeft_id, Category.comp_id]
  rw [whiskerL_id₂]
  exact (Bicategory.whiskerRight_eqToHom_HEq _ rfl).trans hGray

set_option backward.isDefEq.respectTransparency false in
set_option linter.style.haveILetI false in
private theorem triRightUnitorMapId_heq (a b : B) (X : a ⟶ b) :
    letI := toTricategoryStruct B;
    HEq ((TricategoryStruct.unitR a b).mapId X).hom
      (𝟙 ((TricategoryStruct.unitR a b).map (𝟙 X))) := by
  letI := toTricategoryStruct B
  have hComp : HasEqMapId (compPseudofunctor a b b) := fun p =>
    ⟨triCompMapId_eq p, rfl⟩
  have hSect : HasEqMapId
      (Bicategory.Prod.sectL (a ⟶ b) (𝟙 b)).toPseudofunctor := fun _ => ⟨rfl, rfl⟩
  have hUnit := hasEqMapId_comp hSect hComp
  rcases hUnit X with ⟨p, hp⟩
  change HEq
    (((Bicategory.Prod.sectL (a ⟶ b) (𝟙 b)).toPseudofunctor.comp
      (compPseudofunctor a b b)).mapId X).hom
    (𝟙 (((Bicategory.Prod.sectL (a ⟶ b) (𝟙 b)).toPseudofunctor.comp
      (compPseudofunctor a b b)).map (𝟙 X)))
  exact (heq_of_eq (congrArg Iso.hom hp)).trans (eqToHom_heq_id_dom _ _ p)

set_option backward.isDefEq.respectTransparency false in
set_option linter.style.haveILetI false in
private theorem triRightUnitorNaturality_eq (a b : B) {X Y : a ⟶ b} (f : X ⟶ Y) :
    letI := toTricategoryStruct B;
    (TricategoryStruct.unitR a b).map f ≫ eqToHom (Category.comp_id Y) =
      eqToHom (Category.comp_id X) ≫ f := by
  letI := toTricategoryStruct B
  exact eqToHom_square_of_heq (Category.comp_id X) (Category.comp_id Y)
    (triRightUnitorMap_heq a b f)

private theorem tensoratorIdRightSource_eq
    {a b c : B} {X Y : a ⟶ b} (f : X ⟶ Y) (h : b ⟶ c) :
    ((f ▷ₖ h) ≫ (Y ◁ₖ 𝟙 h)) = ((X ◁ₖ 𝟙 h) ≫ (f ▷ₖ h)) := by
  simp only [whiskerL_id₂, Bicategory.Strict.id_comp, Bicategory.Strict.comp_id]

private theorem tensoratorIdRight_hom_eq
    {a b c : B} {X Y : a ⟶ b} (f : X ⟶ Y) (h : b ⟶ c) :
    (GrayCategory.tensorator f (𝟙 h)).hom = eqToHom (tensoratorIdRightSource_eq f h) := by
  rw [GrayCategory.tensorator_id_right]
  simp only [bicategoricalComp, BicategoricalCoherence.right_iso,
    BicategoricalCoherence.left'_iso, BicategoricalCoherence.refl_iso,
    Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Bicategory.Strict.leftUnitor_eqToIso,
    Bicategory.Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv,
    Bicategory.eqToHom_whiskerRight, Bicategory.whiskerLeft_eqToHom,
    Category.id_comp, eqToHom_trans]

set_option backward.isDefEq.respectTransparency false in
set_option linter.style.haveILetI false in
private theorem triRightUnitorMapCompSource_eq (a b : B)
    {X Y Z : a ⟶ b} (f : X ⟶ Y) (g : Y ⟶ Z) :
    letI := toTricategoryStruct B;
    (TricategoryStruct.unitR a b).map (f ≫ g) =
      (TricategoryStruct.unitR a b).map f ≫ (TricategoryStruct.unitR a b).map g := by
  letI := toTricategoryStruct B
  change (((f ≫ g) ▷ₖ 𝟙 b) ≫ (Z ◁ₖ 𝟙 (𝟙 b))) =
    ((f ▷ₖ 𝟙 b) ≫ (Y ◁ₖ 𝟙 (𝟙 b))) ≫
      ((g ▷ₖ 𝟙 b) ≫ (Z ◁ₖ 𝟙 (𝟙 b)))
  simp only [whiskerL_id₂, Bicategory.Strict.comp_id, whiskerR_comp₂]

set_option backward.isDefEq.respectTransparency false in
private theorem triCompMapCompRightIdSource_eq (a b : B)
    {X Y Z : a ⟶ b} (f : X ⟶ Y) (g : Y ⟶ Z) :
    let f₀ : ((X, 𝟙 b) : (a ⟶ b) × (b ⟶ b)) ⟶ (Y, 𝟙 b) := (f, 𝟙 (𝟙 b));
    let g₀ : ((Y, 𝟙 b) : (a ⟶ b) × (b ⟶ b)) ⟶ (Z, 𝟙 b) := (g, 𝟙 (𝟙 b));
    triCompMap (f₀ ≫ g₀) = triCompMap f₀ ≫ triCompMap g₀ := by
  dsimp only
  change (((f ≫ g) ▷ₖ 𝟙 b) ≫ (Z ◁ₖ (𝟙 (𝟙 b) ≫ 𝟙 (𝟙 b)))) =
    ((f ▷ₖ 𝟙 b) ≫ (Y ◁ₖ 𝟙 (𝟙 b))) ≫
      ((g ▷ₖ 𝟙 b) ≫ (Z ◁ₖ 𝟙 (𝟙 b)))
  simp only [whiskerL_id₂, Bicategory.Strict.comp_id, whiskerR_comp₂]

set_option backward.isDefEq.respectTransparency false in
private theorem triCompMapCompRightId_hom_eq (a b : B)
    {X Y Z : a ⟶ b} (f : X ⟶ Y) (g : Y ⟶ Z) :
    let f₀ : ((X, 𝟙 b) : (a ⟶ b) × (b ⟶ b)) ⟶ (Y, 𝟙 b) := (f, 𝟙 (𝟙 b));
    let g₀ : ((Y, 𝟙 b) : (a ⟶ b) × (b ⟶ b)) ⟶ (Z, 𝟙 b) := (g, 𝟙 (𝟙 b));
    ((compPseudofunctor a b b).mapComp f₀ g₀).hom =
      eqToHom (triCompMapCompRightIdSource_eq a b f g) := by
  dsimp only
  simp only [compPseudofunctor, Iso.trans_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.symm_hom, tensoratorIdRight_hom_eq,
    Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    Bicategory.whiskerLeft_eqToHom, Bicategory.eqToHom_whiskerRight, eqToHom_trans]

set_option backward.isDefEq.respectTransparency false in
set_option linter.style.haveILetI false in
private theorem triRightUnitorMapComp_hom_eq (a b : B)
    {X Y Z : a ⟶ b} (f : X ⟶ Y) (g : Y ⟶ Z) :
    letI := toTricategoryStruct B;
    ((TricategoryStruct.unitR a b).mapComp f g).hom =
      eqToHom (triRightUnitorMapCompSource_eq a b f g) := by
  letI := toTricategoryStruct B
  let S := (Bicategory.Prod.sectL (a ⟶ b) (𝟙 b)).toPseudofunctor
  let C := compPseudofunctor a b b
  have hSect : ∃ p : S.map (f ≫ g) = S.map f ≫ S.map g,
      S.mapComp f g = eqToIso p := by
    refine ⟨?_, ?_⟩
    · change ((f ≫ g, 𝟙 (𝟙 b)) : (X, 𝟙 b) ⟶ (Z, 𝟙 b)) =
        (f ≫ g, 𝟙 (𝟙 b) ≫ 𝟙 (𝟙 b))
      exact congrArg₂ Prod.mk rfl (Bicategory.Strict.id_comp (𝟙 (𝟙 b))).symm
    · change Iso.prod (Iso.refl (f ≫ g)) (λ_ (𝟙 (𝟙 b))).symm = eqToIso _
      rw [Bicategory.Strict.leftUnitor_eqToIso]
      exact isoProd_eqToIso rfl (Bicategory.Strict.id_comp (𝟙 (𝟙 b))).symm
  rcases hSect with ⟨p, hp⟩
  have hRaw : (C.mapComp (S.map f) (S.map g)).hom =
      eqToHom (triCompMapCompRightIdSource_eq a b f g) :=
    triCompMapCompRightId_hom_eq a b f g
  change (C.map₂Iso (S.mapComp f g) ≪≫ C.mapComp (S.map f) (S.map g)).hom = _
  rw [hp, PrelaxFunctor.map₂Iso_eqToIso, Iso.trans_hom, hRaw]
  simp only [eqToIso.hom, eqToHom_trans]

set_option backward.isDefEq.respectTransparency false in
set_option linter.style.haveILetI false in
private theorem triRightUnitorNaturalityComp_eq (a b : B)
    {X Y Z : a ⟶ b} (f : X ⟶ Y) (g : Y ⟶ Z) :
    letI := toTricategoryStruct B;
    let appX := eqToHom (Category.comp_id X);
    let appY := eqToHom (Category.comp_id Y);
    let appZ := eqToHom (Category.comp_id Z);
    eqToHom (triRightUnitorNaturality_eq a b (f ≫ g)) ≫
        appX ◁ ((Pseudofunctor.id (a ⟶ b)).mapComp f g).hom =
      ((TricategoryStruct.unitR a b).mapComp f g).hom ▷ appZ ≫
        (α_ ((TricategoryStruct.unitR a b).map f)
          ((TricategoryStruct.unitR a b).map g) appZ).hom ≫
        (TricategoryStruct.unitR a b).map f ◁
          eqToHom (triRightUnitorNaturality_eq a b g) ≫
        (α_ ((TricategoryStruct.unitR a b).map f) appY g).inv ≫
        eqToHom (triRightUnitorNaturality_eq a b f) ▷ g ≫
        (α_ appX f g).hom := by
  letI := toTricategoryStruct B
  dsimp only
  simp only [triRightUnitorMapComp_hom_eq, Pseudofunctor.id_mapComp, Iso.refl_hom,
    Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    Bicategory.eqToHom_whiskerRight, Bicategory.whiskerLeft_eqToHom,
    whiskerLeft_id, Category.comp_id, eqToHom_trans]

/-- Forward strict right-unit comparison over the actual Gray unit pseudofunctor. -/
noncomputable def rightUnitorHom (a b : B) :
    letI := toTricategoryStruct B;
    Pseudofunctor.StrongTrans (TricategoryStruct.unitR a b)
      (Pseudofunctor.id (a ⟶ b)) :=
  letI := toTricategoryStruct B;
  { app := fun X => eqToHom (Category.comp_id X)
    naturality := fun f => eqToIso (by exact triRightUnitorNaturality_eq a b f)
    naturality_naturality := fun {X Y} {f g} Γ => by
      have hLeft : HEq
          ((TricategoryStruct.unitR a b).map₂ Γ ▷ eqToHom (Category.comp_id Y))
          ((TricategoryStruct.unitR a b).map₂ Γ) := Bicategory.whiskerRight_eqToHom_HEq _ _
      have hRight : HEq (eqToHom (Category.comp_id X) ◁ Γ) Γ :=
        Bicategory.eqToHom_whiskerLeft_HEq _ _
      have hCore := hLeft.trans (triRightUnitorMap₂_heq a b Γ) |>.trans hRight.symm
      exact eqToHom_square_of_heq
        (triRightUnitorNaturality_eq a b f) (triRightUnitorNaturality_eq a b g) hCore
    naturality_id := fun X => by
      let app := eqToHom (Category.comp_id X)
      let mapL := ((TricategoryStruct.unitR a b).mapId X).hom
      let mapR := ((Pseudofunctor.id (a ⟶ b)).mapId X).hom
      change eqToHom (triRightUnitorNaturality_eq a b (𝟙 X)) ≫ app ◁ mapR =
        mapL ▷ app ≫ (λ_ app).hom ≫ (ρ_ app).inv
      have hMapL := triRightUnitorMapId_heq a b X
      have hMapR : HEq mapR (𝟙 ((Pseudofunctor.id (a ⟶ b)).map (𝟙 X))) := HEq.rfl
      have hLeft : HEq
          (eqToHom (triRightUnitorNaturality_eq a b (𝟙 X)) ≫ app ◁ mapR)
          (𝟙 ((Pseudofunctor.id (a ⟶ b)).map (𝟙 X))) :=
        (eqToHom_comp_heq ..).trans ((Bicategory.eqToHom_whiskerLeft_HEq _ _).trans hMapR)
      have hFirst : HEq (mapL ▷ app) mapL := Bicategory.whiskerRight_eqToHom_HEq _ _
      have hStrip : HEq (mapL ▷ app ≫ (λ_ app).hom ≫ (ρ_ app).inv) (mapL ▷ app) := by
        simp only [Bicategory.Strict.leftUnitor_eqToIso,
          Bicategory.Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv]
        exact (heq_of_eq (Category.assoc _ _ _).symm).trans
          ((comp_eqToHom_heq ..).trans (comp_eqToHom_heq ..))
      have hRight : HEq (mapL ▷ app ≫ (λ_ app).hom ≫ (ρ_ app).inv)
          (𝟙 ((TricategoryStruct.unitR a b).map (𝟙 X))) :=
        hStrip.trans (hFirst.trans hMapL)
      have hId := id₂_heq_full (D := (a ⟶ b))
        (Category.comp_id X) (Category.comp_id X) (triRightUnitorMap_heq a b (𝟙 X))
      exact eq_of_heq (hLeft.trans (hId.symm.trans hRight.symm))
    naturality_comp := fun f g => by
      exact triRightUnitorNaturalityComp_eq a b f g }

set_option backward.isDefEq.respectTransparency false in
set_option linter.style.haveILetI false in
private theorem triRightUnitorInvNaturality_eq (a b : B) {X Y : a ⟶ b} (f : X ⟶ Y) :
    letI := toTricategoryStruct B;
    f ≫ eqToHom (Category.comp_id Y).symm =
      eqToHom (Category.comp_id X).symm ≫ (TricategoryStruct.unitR a b).map f := by
  letI := toTricategoryStruct B
  simpa only [eqToIso.inv] using (Iso.conj_sq
    (eqToIso (Category.comp_id Y)) (eqToIso (Category.comp_id X))
    ((TricategoryStruct.unitR a b).map f) f
    (triRightUnitorNaturality_eq a b f)).symm

set_option backward.isDefEq.respectTransparency false in
set_option linter.style.haveILetI false in
private theorem triRightUnitorInvNaturalityComp_eq (a b : B)
    {X Y Z : a ⟶ b} (f : X ⟶ Y) (g : Y ⟶ Z) :
    letI := toTricategoryStruct B;
    let appX := eqToHom (Category.comp_id X).symm;
    let appY := eqToHom (Category.comp_id Y).symm;
    let appZ := eqToHom (Category.comp_id Z).symm;
    eqToHom (triRightUnitorInvNaturality_eq a b (f ≫ g)) ≫
        appX ◁ ((TricategoryStruct.unitR a b).mapComp f g).hom =
      ((Pseudofunctor.id (a ⟶ b)).mapComp f g).hom ▷ appZ ≫
        (α_ f g appZ).hom ≫
        f ◁ eqToHom (triRightUnitorInvNaturality_eq a b g) ≫
        (α_ f appY ((TricategoryStruct.unitR a b).map g)).inv ≫
        eqToHom (triRightUnitorInvNaturality_eq a b f) ▷
          (TricategoryStruct.unitR a b).map g ≫
        (α_ appX ((TricategoryStruct.unitR a b).map f)
          ((TricategoryStruct.unitR a b).map g)).hom := by
  letI := toTricategoryStruct B
  dsimp only
  let tail : ((f ≫ g) ≫ eqToHom (Category.comp_id Z).symm) ⟶
      eqToHom (Category.comp_id X).symm ≫
        ((TricategoryStruct.unitR a b).map f ≫ (TricategoryStruct.unitR a b).map g) :=
    (α_ f g (eqToHom (Category.comp_id Z).symm)).hom ≫
      f ◁ eqToHom (triRightUnitorInvNaturality_eq a b g) ≫
      (α_ f (eqToHom (Category.comp_id Y).symm)
        ((TricategoryStruct.unitR a b).map g)).inv ≫
      eqToHom (triRightUnitorInvNaturality_eq a b f) ▷
        (TricategoryStruct.unitR a b).map g ≫
      (α_ (eqToHom (Category.comp_id X).symm)
        ((TricategoryStruct.unitR a b).map f)
        ((TricategoryStruct.unitR a b).map g)).hom
  have hFirst :
      ((Pseudofunctor.id (a ⟶ b)).mapComp f g).hom ▷
          eqToHom (Category.comp_id Z).symm =
        𝟙 ((f ≫ g) ≫ eqToHom (Category.comp_id Z).symm) :=
    id_whiskerRight (f ≫ g) _
  have hIdComp :
      (((Pseudofunctor.id (a ⟶ b)).mapComp f g).hom ▷
          eqToHom (Category.comp_id Z).symm) ≫ tail = tail :=
    (congrArg (fun z => z ≫ tail) hFirst).trans (Category.id_comp tail)
  change eqToHom (triRightUnitorInvNaturality_eq a b (f ≫ g)) ≫
      eqToHom (Category.comp_id X).symm ◁ ((TricategoryStruct.unitR a b).mapComp f g).hom =
    (((Pseudofunctor.id (a ⟶ b)).mapComp f g).hom ▷
      eqToHom (Category.comp_id Z).symm) ≫ tail
  rw [hIdComp]
  dsimp only [tail]
  simp only [triRightUnitorMapComp_hom_eq,
    Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    Bicategory.eqToHom_whiskerRight, Bicategory.whiskerLeft_eqToHom,
    eqToHom_trans]

/-- Inverse strict right-unit comparison, using the same actual unit pseudofunctor. -/
noncomputable def rightUnitorInv (a b : B) :
    letI := toTricategoryStruct B;
    Pseudofunctor.StrongTrans (Pseudofunctor.id (a ⟶ b))
      (TricategoryStruct.unitR a b) :=
  letI := toTricategoryStruct B;
  { app := fun X => eqToHom (Category.comp_id X).symm
    naturality := fun f => eqToIso (by exact triRightUnitorInvNaturality_eq a b f)
    naturality_naturality := fun {X Y} {f g} Γ => by
      have hLeft : HEq (Γ ▷ eqToHom (Category.comp_id Y).symm) Γ :=
        Bicategory.whiskerRight_eqToHom_HEq _ _
      have hRight : HEq
          (eqToHom (Category.comp_id X).symm ◁ (TricategoryStruct.unitR a b).map₂ Γ)
          ((TricategoryStruct.unitR a b).map₂ Γ) := Bicategory.eqToHom_whiskerLeft_HEq _ _
      have hCore := hLeft.trans (triRightUnitorMap₂_heq a b Γ).symm |>.trans hRight.symm
      exact eqToHom_square_of_heq
        (triRightUnitorInvNaturality_eq a b f) (triRightUnitorInvNaturality_eq a b g) hCore
    naturality_id := fun X => by
      let app := eqToHom (Category.comp_id X).symm
      let mapL := ((Pseudofunctor.id (a ⟶ b)).mapId X).hom
      let mapR := ((TricategoryStruct.unitR a b).mapId X).hom
      change eqToHom (triRightUnitorInvNaturality_eq a b (𝟙 X)) ≫ app ◁ mapR =
        mapL ▷ app ≫ (λ_ app).hom ≫ (ρ_ app).inv
      have hMapL : HEq mapL (𝟙 ((Pseudofunctor.id (a ⟶ b)).map (𝟙 X))) := HEq.rfl
      have hMapR := triRightUnitorMapId_heq a b X
      have hLeft : HEq
          (eqToHom (triRightUnitorInvNaturality_eq a b (𝟙 X)) ≫ app ◁ mapR)
          (𝟙 ((TricategoryStruct.unitR a b).map (𝟙 X))) :=
        (eqToHom_comp_heq ..).trans ((Bicategory.eqToHom_whiskerLeft_HEq _ _).trans hMapR)
      have hFirst : HEq (mapL ▷ app) mapL := Bicategory.whiskerRight_eqToHom_HEq _ _
      have hStrip : HEq (mapL ▷ app ≫ (λ_ app).hom ≫ (ρ_ app).inv) (mapL ▷ app) := by
        simp only [Bicategory.Strict.leftUnitor_eqToIso,
          Bicategory.Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv]
        exact (heq_of_eq (Category.assoc _ _ _).symm).trans
          ((comp_eqToHom_heq ..).trans (comp_eqToHom_heq ..))
      have hRight : HEq (mapL ▷ app ≫ (λ_ app).hom ≫ (ρ_ app).inv)
          (𝟙 ((Pseudofunctor.id (a ⟶ b)).map (𝟙 X))) :=
        hStrip.trans (hFirst.trans hMapL)
      have hId := id₂_heq_full (D := (a ⟶ b))
        (Category.comp_id X).symm (Category.comp_id X).symm
        (triRightUnitorMap_heq a b (𝟙 X)).symm
      exact eq_of_heq (hLeft.trans (hId.symm.trans hRight.symm))
    naturality_comp := fun f g => by
      exact triRightUnitorInvNaturalityComp_eq a b f g }

set_option backward.isDefEq.respectTransparency false in
set_option linter.style.haveILetI false in
private theorem triRightUnitorUnitApp_eq (a b : B)
    (X : a ⟶ b) :
    letI := toTricategoryStruct B;
    (Pseudofunctor.StrongTrans.id (TricategoryStruct.unitR a b)).app X =
      (Pseudofunctor.StrongTrans.vcomp (rightUnitorHom a b)
        (rightUnitorInv a b)).app X := by
  letI := toTricategoryStruct B
  change 𝟙 (X ≫ 𝟙 b) =
    eqToHom (Category.comp_id X) ≫
      eqToHom (Category.comp_id X).symm
  exact (eqToIso (Category.comp_id X)).hom_inv_id.symm

set_option backward.isDefEq.respectTransparency false in
set_option linter.style.haveILetI false in
private theorem triRightUnitorCounitApp_eq (a b : B)
    (X : a ⟶ b) :
    letI := toTricategoryStruct B;
    (Pseudofunctor.StrongTrans.vcomp (rightUnitorInv a b)
      (rightUnitorHom a b)).app X =
        (Pseudofunctor.StrongTrans.id (Pseudofunctor.id (a ⟶ b))).app X := by
  letI := toTricategoryStruct B
  change eqToHom (Category.comp_id X).symm ≫
    eqToHom (Category.comp_id X) = 𝟙 X
  exact (eqToIso (Category.comp_id X)).inv_hom_id

set_option backward.isDefEq.respectTransparency false in
set_option linter.style.haveILetI false in
private theorem triRightUnitorUnitNaturality_eq (a b : B)
    {X Y : a ⟶ b} (f : X ⟶ Y) :
    letI := toTricategoryStruct B;
    (TricategoryStruct.unitR a b).map f ◁
        eqToHom (triRightUnitorUnitApp_eq a b Y) ≫
          ((Pseudofunctor.StrongTrans.vcomp (rightUnitorHom a b)
            (rightUnitorInv a b)).naturality f).hom =
      ((Pseudofunctor.StrongTrans.id (TricategoryStruct.unitR a b)).naturality f).hom ≫
        eqToHom (triRightUnitorUnitApp_eq a b X) ▷
          (TricategoryStruct.unitR a b).map f := by
  letI := toTricategoryStruct B
  change (TricategoryStruct.unitR a b).map f ◁
        eqToHom (triRightUnitorUnitApp_eq a b Y) ≫
      (α_ ((TricategoryStruct.unitR a b).map f)
        (eqToHom (Category.comp_id Y))
        (eqToHom (Category.comp_id Y).symm)).inv ≫
      eqToHom (triRightUnitorNaturality_eq a b f) ▷
        eqToHom (Category.comp_id Y).symm ≫
      (α_ (eqToHom (Category.comp_id X))
        ((Pseudofunctor.id (a ⟶ b)).map f)
        (eqToHom (Category.comp_id Y).symm)).hom ≫
      eqToHom (Category.comp_id X) ◁
        eqToHom (triRightUnitorInvNaturality_eq a b f) ≫
      (α_ (eqToHom (Category.comp_id X))
        (eqToHom (Category.comp_id X).symm)
        ((TricategoryStruct.unitR a b).map f)).inv =
    ((ρ_ ((TricategoryStruct.unitR a b).map f)).hom ≫
      (λ_ ((TricategoryStruct.unitR a b).map f)).inv) ≫
      eqToHom (triRightUnitorUnitApp_eq a b X) ▷
        (TricategoryStruct.unitR a b).map f
  simp only [Bicategory.Strict.associator_eqToIso,
    Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
    eqToIso.hom, eqToIso.inv, Bicategory.whiskerLeft_eqToHom,
    Bicategory.eqToHom_whiskerRight, eqToHom_trans]

set_option backward.isDefEq.respectTransparency false in
set_option linter.style.haveILetI false in
private theorem triRightUnitorCounitNaturality_eq (a b : B)
    {X Y : a ⟶ b} (f : X ⟶ Y) :
    letI := toTricategoryStruct B;
    (Pseudofunctor.id (a ⟶ b)).map f ◁
        eqToHom (triRightUnitorCounitApp_eq a b Y) ≫
          ((Pseudofunctor.StrongTrans.id (Pseudofunctor.id (a ⟶ b))).naturality f).hom =
      ((Pseudofunctor.StrongTrans.vcomp (rightUnitorInv a b)
        (rightUnitorHom a b)).naturality f).hom ≫
          eqToHom (triRightUnitorCounitApp_eq a b X) ▷
            (Pseudofunctor.id (a ⟶ b)).map f := by
  letI := toTricategoryStruct B
  change (Pseudofunctor.id (a ⟶ b)).map f ◁
        eqToHom (triRightUnitorCounitApp_eq a b Y) ≫
      ((ρ_ ((Pseudofunctor.id (a ⟶ b)).map f)).hom ≫
        (λ_ ((Pseudofunctor.id (a ⟶ b)).map f)).inv) =
    ((α_ ((Pseudofunctor.id (a ⟶ b)).map f)
        (eqToHom (Category.comp_id Y).symm)
        (eqToHom (Category.comp_id Y))).inv ≫
      eqToHom (triRightUnitorInvNaturality_eq a b f) ▷
        eqToHom (Category.comp_id Y) ≫
      (α_ (eqToHom (Category.comp_id X).symm)
        ((TricategoryStruct.unitR a b).map f)
        (eqToHom (Category.comp_id Y))).hom ≫
      eqToHom (Category.comp_id X).symm ◁
        eqToHom (triRightUnitorNaturality_eq a b f) ≫
      (α_ (eqToHom (Category.comp_id X).symm)
        (eqToHom (Category.comp_id X))
        ((Pseudofunctor.id (a ⟶ b)).map f)).inv) ≫
      eqToHom (triRightUnitorCounitApp_eq a b X) ▷
        (Pseudofunctor.id (a ⟶ b)).map f
  simp only [Bicategory.Strict.associator_eqToIso,
    Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
    eqToIso.hom, eqToIso.inv, Bicategory.whiskerLeft_eqToHom,
    Bicategory.eqToHom_whiskerRight, eqToHom_trans]

/-- Right unitor equivalence for a Gray-category, under the locally
installed `toTricategoryStruct`, in the exact `TricategoryData` orientation
`unitR ≌ id`. Object components are strict outer `Category.comp_id`;
unit/counit are strict `eqToIso` transports discharged by Gray whiskering
unit laws and the tensorator unit law, packaged with `mkOfAdjointifyCounit`
mirroring `associatorEquivalence` and bundled by `toTricategoryData`. -/
noncomputable def rightUnitorEquivalence (a b : B) :
    letI := toTricategoryStruct B;
    Bicategory.Equivalence (TricategoryStruct.unitR a b)
      (Pseudofunctor.id (a ⟶ b)) :=
  letI := toTricategoryStruct B;
  Bicategory.Equivalence.mkOfAdjointifyCounit
    (show 𝟙 _ ≅ rightUnitorHom a b ≫ rightUnitorInv a b from
      Pseudofunctor.StrongTrans.isoMk
        (fun X => eqToIso (by exact triRightUnitorUnitApp_eq a b X)) (by
          intro X Y f
          exact triRightUnitorUnitNaturality_eq a b f))
    (show rightUnitorInv a b ≫ rightUnitorHom a b ≅ 𝟙 _ from
      Pseudofunctor.StrongTrans.isoMk
        (fun X => eqToIso (by exact triRightUnitorCounitApp_eq a b X)) (by
          intro X Y f
          exact triRightUnitorCounitNaturality_eq a b f))

/-- Every Gray-category carries tricategory coherence data over its strict
`toTricategoryStruct`: the associator and left/right unitor
equivalences above, in the exact `TricategoryData` orientations. The later
declarations in this file add the modification cells and full tricategory
axioms; the bundled collection of Gray-categories is not built here. -/
@[instance_reducible]
noncomputable def toTricategoryData (B : Type u) [GrayCategory.{x, w, v} B] :
    TricategoryData.{x, w, v, u} B where
  __ := toTricategoryStruct B
  associator := fun {a b c d} => associatorEquivalence a b c d
  leftUnitor := fun {a b} => leftUnitorEquivalence a b
  rightUnitor := fun {a b} => rightUnitorEquivalence a b

@[simp]
theorem toTricategoryData_toTricategoryStruct :
    (toTricategoryData B).toTricategoryStruct = toTricategoryStruct B :=
  rfl

private theorem toTricategoryData_associator {a b c d : B} :
    (toTricategoryData B).associator = associatorEquivalence a b c d :=
  rfl

private theorem toTricategoryData_leftUnitor {a b : B} :
    (toTricategoryData B).leftUnitor = leftUnitorEquivalence a b :=
  rfl

private theorem toTricategoryData_rightUnitor {a b : B} :
    (toTricategoryData B).rightUnitor = rightUnitorEquivalence a b :=
  rfl

open TricategoryStruct TricategoryData

@[simp]
theorem toTricategoryData_assoc₂ {d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    letI := toTricategoryData B;
    assoc₂ f g h = eqToHom (Category.assoc f g h) :=
  rfl

/-- For the Gray-induced tricategory data, associator naturality is the
canonical equality transport obtained from strict outer associativity. -/
theorem toTricategoryData_assocNat_hom {d : B} {f f' : a ⟶ b} {g g' : b ⟶ c}
    {h h' : c ⟶ d} (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    letI := toTricategoryData B;
    (TricategoryData.assocNat u₁ u₂ u₃).hom =
      eqToHom (show ((u₁ ⊗ₜ u₂) ⊗ₜ u₃) ≫ α_ₜ f' g' h' =
        α_ₜ f g h ≫ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃)) by
        exact triAssocNaturality_eq a b c d
          (X := (f, g, h)) (Y := (f', g', h'))
          (u₁, u₂, u₃)) := by
  rfl

@[simp]
theorem toTricategoryData_lUnit₂ (f : a ⟶ b) :
    letI := toTricategoryData B;
    lUnit₂ f = eqToHom (Category.id_comp f) :=
  rfl

@[simp]
theorem toTricategoryData_rUnit₂Inv (f : a ⟶ b) :
    letI := toTricategoryData B;
    rUnit₂Inv f = eqToHom (Category.comp_id f).symm :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Gray right whiskering preserves equality transport in the selected induced data. -/
private theorem grayWhiskerR_eqToHom {a b c : B} {f f' : a ⟶ b}
    (p : f = f') (g : b ⟶ c) :
    letI := toTricategoryData B;
    eqToHom p ▷ₖ g = eqToHom (congrArg (fun h => h ≫ g) p) := by
  let := toTricategoryData B
  subst p
  simp only [eqToHom_refl, whiskerR_id₂]

set_option backward.isDefEq.respectTransparency false in
/-- Gray left whiskering preserves equality transport in the selected induced data. -/
private theorem grayWhiskerL_eqToHom {a b c : B} (f : a ⟶ b)
    {g g' : b ⟶ c} (p : g = g') :
    letI := toTricategoryData B;
    f ◁ₖ eqToHom p = eqToHom (congrArg (fun h => f ≫ h) p) := by
  let := toTricategoryData B
  subst p
  simp only [eqToHom_refl, whiskerL_id₂]

set_option backward.isDefEq.respectTransparency false in
/-- The actual Gray-induced `μ` source is the identity 2-cell: the three
structural components combine to equality transport around a closed path. -/
private theorem unitSrc_eq_id (f : a ⟶ b) (g : b ⟶ c) :
    letI := toTricategoryData B;
    unitSrc f g = 𝟙 (f ≫ g) := by
  let := toTricategoryData B
  simp only [unitSrc, toTricategoryData_rUnit₂Inv, toTricategoryData_assoc₂,
    toTricategoryData_lUnit₂, whiskerRight₂, whiskerLeft₂, toTricategoryStruct_comp_map,
    whiskerR_id₂, whiskerL_id₂, Bicategory.Strict.comp_id, Bicategory.Strict.id_comp,
    grayWhiskerR_eqToHom, grayWhiskerL_eqToHom, eqToHom_trans, eqToHom_refl]

/-- Private Gray-induced unitor `μ`: the `unitSrc` 2-cell is isomorphic to the
identity 2-cell, via `eqToIso` of `unitSrc_eq_id`. Exact
`TricategoryCells.unitor` orientation `unitSrc f g ≅ 𝟙 (f ≫ g)`. -/
private noncomputable def triUnitor (f : a ⟶ b) (g : b ⟶ c) :
    letI := toTricategoryData B;
    unitSrc f g ≅ 𝟙 (f ≫ g) :=
  letI := toTricategoryData B;
  eqToIso (unitSrc_eq_id f g)

set_option backward.isDefEq.respectTransparency false in
/-- The compositor endpoints agree when its left tensorator input is equality transport. -/
private theorem grayCompEqToHomLeftSource_eq
    {X Y Z : a ⟶ b} {P Q R : b ⟶ c}
    (η : X ⟶ Y) (θ : P ⟶ Q) (κ : Q ⟶ R) (p : Y = Z) :
    letI := toTricategoryData B;
    let u : (X, P) ⟶ (Y, Q) := (η, θ);
    let v : (Y, Q) ⟶ (Z, R) := (eqToHom p, κ);
    (compPseudofunctor a b c).map (u ≫ v) =
      (compPseudofunctor a b c).map u ≫ (compPseudofunctor a b c).map v := by
  let := toTricategoryData B
  subst p
  change (((η ≫ 𝟙 Y) ▷ₖ P) ≫ (Y ◁ₖ (θ ≫ κ))) =
    ((η ▷ₖ P) ≫ (Y ◁ₖ θ)) ≫ ((𝟙 Y ▷ₖ Q) ≫ (Y ◁ₖ κ))
  simp only [Bicategory.Strict.comp_id, whiskerL_comp₂, whiskerR_id₂,
    Bicategory.Strict.id_comp, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The actual compositor with a structural left tensorator input is equality transport. -/
private theorem grayCompEqToHomLeft
    {X Y Z : a ⟶ b} {P Q R : b ⟶ c}
    (η : X ⟶ Y) (θ : P ⟶ Q) (κ : Q ⟶ R) (p : Y = Z) :
    letI := toTricategoryData B;
    let u : (X, P) ⟶ (Y, Q) := (η, θ);
    let v : (Y, Q) ⟶ (Z, R) := (eqToHom p, κ);
    (compPseudofunctor a b c).mapComp u v =
      eqToIso (grayCompEqToHomLeftSource_eq η θ κ p) := by
  let := toTricategoryData B
  subst p
  apply Iso.ext
  simp only [compPseudofunctor, eqToHom_refl, Iso.trans_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.symm_hom, tensoratorIdLeft_hom_eq,
    Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    Bicategory.whiskerLeft_eqToHom, Bicategory.eqToHom_whiskerRight, eqToHom_trans]

set_option backward.isDefEq.respectTransparency false in
/-- The compositor endpoints agree when its right tensorator input is equality transport. -/
private theorem grayCompEqToHomRightSource_eq
    {X Y Z : a ⟶ b} {P Q R : b ⟶ c}
    (η : X ⟶ Y) (κ : Y ⟶ Z) (θ : Q ⟶ R) (p : P = Q) :
    letI := toTricategoryData B;
    let u : (X, P) ⟶ (Y, Q) := (η, eqToHom p);
    let v : (Y, Q) ⟶ (Z, R) := (κ, θ);
    (compPseudofunctor a b c).map (u ≫ v) =
      (compPseudofunctor a b c).map u ≫ (compPseudofunctor a b c).map v := by
  let := toTricategoryData B
  subst p
  change (((η ≫ κ) ▷ₖ P) ≫ (Z ◁ₖ (𝟙 P ≫ θ))) =
    ((η ▷ₖ P) ≫ (Y ◁ₖ 𝟙 P)) ≫ ((κ ▷ₖ P) ≫ (Z ◁ₖ θ))
  simp only [Bicategory.Strict.id_comp, whiskerR_comp₂, whiskerL_id₂,
    Bicategory.Strict.comp_id, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The actual compositor with a structural right tensorator input is equality transport. -/
private theorem grayCompEqToHomRight
    {X Y Z : a ⟶ b} {P Q R : b ⟶ c}
    (η : X ⟶ Y) (κ : Y ⟶ Z) (θ : Q ⟶ R) (p : P = Q) :
    letI := toTricategoryData B;
    let u : (X, P) ⟶ (Y, Q) := (η, eqToHom p);
    let v : (Y, Q) ⟶ (Z, R) := (κ, θ);
    (compPseudofunctor a b c).mapComp u v =
      eqToIso (grayCompEqToHomRightSource_eq η κ θ p) := by
  let := toTricategoryData B
  subst p
  apply Iso.ext
  simp only [compPseudofunctor, eqToHom_refl, Iso.trans_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.symm_hom, tensoratorIdRight_hom_eq,
    Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    Bicategory.whiskerLeft_eqToHom, Bicategory.eqToHom_whiskerRight, eqToHom_trans]

set_option backward.isDefEq.respectTransparency false in
/-- The selected data use the actual Gray composition pseudofunctor. -/
private theorem grayDataComp_eq (a b c : B) :
    letI := toTricategoryData B;
    (TricategoryStruct.comp' (a := a) (b := b) (c := c)) = compPseudofunctor a b c :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The actual left-unitor naturality cell is equality transport. -/
private theorem grayLUnitNat_eqToIso {f f' : a ⟶ b} (u : f ⟶ f') :
    letI := toTricategoryData B;
    lUnitNat u = eqToIso (triLeftUnitorNaturality_eq a b u) :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The actual inverse right-unitor naturality cell is equality transport. -/
private theorem grayRUnitInvNat_eqToIso {f f' : a ⟶ b} (u : f ⟶ f') :
    letI := toTricategoryData B;
    rUnitInvNat u = eqToIso (triRightUnitorInvNaturality_eq a b u) :=
  rfl

/-- The right-left unit comparison in a strict hom-bicategory is equality transport. -/
private theorem grayRightLeftUnitor_eqToIso
    {D : Type u} [Bicategory.{w, v} D] [Bicategory.Strict D]
    {X Y : D} (u : X ⟶ Y) :
    (ρ_ u) ≪≫ (λ_ u).symm =
      eqToIso ((Bicategory.Strict.comp_id u).trans (Bicategory.Strict.id_comp u).symm) := by
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom,
    Bicategory.Strict.rightUnitor_eqToIso, Bicategory.Strict.leftUnitor_eqToIso,
    eqToIso.hom, eqToIso.inv, eqToHom_trans]

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the actual Gray-induced `μ`. The two mapped unitor squares retain
their genuine compositors; structural tensorators and the proved associator
naturality then reduce the complete paste to equality transport. -/
private theorem triUnitor_naturality {f f' : a ⟶ b} {g g' : b ⟶ c}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') :
    letI := toTricategoryData B;
    (u₁ ⊗ₜ u₂) ◁ (triUnitor f' g').hom ≫ unitTgtNat u₁ u₂ =
    unitSrcNat u₁ u₂ ≫ (triUnitor f g).hom ▷ (u₁ ⊗ₜ u₂) := by
  let := toTricategoryData B
  have h₁ := grayCompEqToHomLeft u₁ u₂ (𝟙 g') (Category.comp_id f').symm
  have h₂ := grayCompEqToHomRight (eqToHom (Category.comp_id f).symm)
    (u₁ ▷ₜ 𝟙 b) u₂ (rfl : g = g)
  have h₃ := grayCompEqToHomLeft u₁ (𝟙 b ◁ₜ u₂)
    (eqToHom (Category.id_comp g')) (rfl : f' = f')
  have h₄ := grayCompEqToHomRight (𝟙 f) u₁ u₂ (Category.id_comp g)
  simp only [eqToHom_refl] at h₂ h₃
  simp only [unitSrcNat, squareTensorRight, squareTensorLeft,
    grayLUnitNat_eqToIso, grayRUnitInvNat_eqToIso,
    toTricategoryData_assocNat_hom, toTricategoryData_rUnit₂Inv,
    toTricategoryData_assoc₂, toTricategoryData_lUnit₂, grayDataComp_eq,
    h₁, h₂, h₃, h₄, grayRightLeftUnitor_eqToIso,
    isoProd_eqToIso]
  rw [PrelaxFunctor.map₂Iso_eqToIso, PrelaxFunctor.map₂Iso_eqToIso]
  simp only [unitTgtNat, triUnitor, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, eqToIso.hom, eqToIso.inv,
    bicategoricalComp, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso,
    Bicategory.Strict.associator_eqToIso, Bicategory.Strict.leftUnitor_eqToIso,
    Bicategory.Strict.rightUnitor_eqToIso, Bicategory.whiskerLeft_eqToHom,
    Bicategory.eqToHom_whiskerRight, eqToHom_trans,
    Category.id_comp, Category.comp_id, id_whiskerRight]

set_option backward.isDefEq.respectTransparency false in
/-- The actual Gray-induced pentagon endpoints are the same equality transport. -/
private theorem pentSrc_eq_pentTgt {d e : B} (f : a ⟶ b) (g : b ⟶ c)
    (h : c ⟶ d) (i : d ⟶ e) :
    letI := toTricategoryData B;
    pentSrc f g h i = pentTgt f g h i := by
  let := toTricategoryData B
  simp only [pentSrc, pentTgt, toTricategoryData_assoc₂,
    whiskerRight₂, whiskerLeft₂, toTricategoryStruct_comp_map,
    whiskerR_id₂, whiskerL_id₂, Bicategory.Strict.comp_id, Bicategory.Strict.id_comp,
    grayWhiskerR_eqToHom, grayWhiskerL_eqToHom, eqToHom_trans]

/-- Private Gray-induced pentagonator: the `pentSrc` 2-cell is isomorphic to
the `pentTgt` 2-cell, via `eqToIso` of `pentSrc_eq_pentTgt`. Exact
`TricategoryCells.pentagonator` orientation `pentSrc f g h i ≅ pentTgt f g h i`. -/
private noncomputable def triPentagonator {d e : B} (f : a ⟶ b) (g : b ⟶ c)
    (h : c ⟶ d) (i : d ⟶ e) :
    letI := toTricategoryData B;
    pentSrc f g h i ≅ pentTgt f g h i :=
  letI := toTricategoryData B;
  eqToIso (pentSrc_eq_pentTgt f g h i)

set_option backward.isDefEq.respectTransparency false in
/-- The actual associator naturality isomorphism is the proved equality transport. -/
private theorem grayAssocNat_eqToIso {d : B}
    {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    letI := toTricategoryData B;
    assocNat u₁ u₂ u₃ =
      eqToIso (triAssocNaturality_eq a b c d
        (X := (f, g, h)) (Y := (f', g', h')) (u₁, u₂, u₃)) := by
  apply Iso.ext
  exact toTricategoryData_assocNat_hom u₁ u₂ u₃

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the actual Gray-induced pentagonator, with both mapped
associator squares retaining their genuine compositor cells. -/
private theorem triPentagonator_naturality {d e : B} {f f' : a ⟶ b}
    {g g' : b ⟶ c} {h h' : c ⟶ d} {i i' : d ⟶ e}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') (u₄ : i ⟶ i') :
    letI := toTricategoryData B;
    (((u₁ ⊗ₜ u₂) ⊗ₜ u₃) ⊗ₜ u₄) ◁ (triPentagonator f' g' h' i').hom ≫
      pentTgtNat u₁ u₂ u₃ u₄ =
    pentSrcNat u₁ u₂ u₃ u₄ ≫
      (triPentagonator f g h i).hom ▷ (u₁ ⊗ₜ (u₂ ⊗ₜ (u₃ ⊗ₜ u₄))) := by
  let := toTricategoryData B
  have h₁ := grayCompEqToHomLeft ((u₁ ⊗ₜ u₂) ⊗ₜ u₃) u₄ (𝟙 i')
    (Category.assoc f' g' h')
  have h₂ := grayCompEqToHomRight (eqToHom (Category.assoc f g h))
    (u₁ ⊗ₜ (u₂ ⊗ₜ u₃)) u₄ (rfl : i = i)
  have h₃ := grayCompEqToHomLeft u₁ ((u₂ ⊗ₜ u₃) ⊗ₜ u₄)
    (eqToHom (Category.assoc g' h' i')) (rfl : f' = f')
  have h₄ := grayCompEqToHomRight (𝟙 f) u₁ (u₂ ⊗ₜ (u₃ ⊗ₜ u₄))
    (Category.assoc g h i)
  simp only [eqToHom_refl] at h₂ h₃
  simp only [pentSrcNat, pentTgtNat, squareTensorRight, squareTensorLeft,
    grayAssocNat_eqToIso, toTricategoryData_assoc₂, grayDataComp_eq,
    h₁, h₂, h₃, h₄, grayRightLeftUnitor_eqToIso, isoProd_eqToIso]
  rw [PrelaxFunctor.map₂Iso_eqToIso, PrelaxFunctor.map₂Iso_eqToIso]
  simp only [triPentagonator, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, eqToIso.hom, eqToIso.inv,
    bicategoricalComp, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso,
    Bicategory.Strict.associator_eqToIso, Bicategory.whiskerLeft_eqToHom,
    Bicategory.eqToHom_whiskerRight, eqToHom_trans,
    Category.id_comp, Category.comp_id, id_whiskerRight]

set_option backward.isDefEq.respectTransparency false in
/-- The actual Gray-induced left-unitor-compositor endpoints are equality transport. -/
private theorem lUnitSrc_eq_lUnitTgt (f : a ⟶ b) (g : b ⟶ c) :
    letI := toTricategoryData B;
    lUnitSrc f g = lUnitTgt f g := by
  let := toTricategoryData B
  simp only [lUnitSrc, lUnitTgt, toTricategoryData_lUnit₂, toTricategoryData_assoc₂,
    whiskerRight₂, toTricategoryStruct_comp_map, whiskerL_id₂,
    Bicategory.Strict.comp_id, grayWhiskerR_eqToHom, eqToHom_trans]

/-- Private Gray-induced left-unitor-compositor: the `lUnitSrc` 2-cell is
isomorphic to the `lUnitTgt` 2-cell, via `eqToIso` of `lUnitSrc_eq_lUnitTgt`.
Exact `TricategoryCells.leftUnitorComp` orientation
`lUnitSrc f g ≅ lUnitTgt f g`. -/
private noncomputable def triLeftUnitorComp (f : a ⟶ b) (g : b ⟶ c) :
    letI := toTricategoryData B;
    lUnitSrc f g ≅ lUnitTgt f g :=
  letI := toTricategoryData B;
  eqToIso (lUnitSrc_eq_lUnitTgt f g)


set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the actual Gray-induced left-unitor compositor. -/
private theorem triLeftUnitorComp_naturality {f f' : a ⟶ b} {g g' : b ⟶ c}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') :
    letI := toTricategoryData B;
    ((𝟙 a ◁ₜ u₁) ⊗ₜ u₂) ◁ (triLeftUnitorComp f' g').hom ≫ lUnitTgtNat u₁ u₂ =
    lUnitSrcNat u₁ u₂ ≫ (triLeftUnitorComp f g).hom ▷ (u₁ ⊗ₜ u₂) := by
  let := toTricategoryData B
  have h₁ := grayCompEqToHomLeft (𝟙 a ◁ₜ u₁) u₂ (𝟙 g') (Category.id_comp f')
  have h₂ := grayCompEqToHomRight (eqToHom (Category.id_comp f)) u₁ u₂ (rfl : g = g)
  simp only [eqToHom_refl] at h₂
  simp only [lUnitSrcNat, lUnitTgtNat, squareTensorRight,
    grayLUnitNat_eqToIso, grayAssocNat_eqToIso,
    toTricategoryData_lUnit₂, toTricategoryData_assoc₂, grayDataComp_eq,
    h₁, h₂, grayRightLeftUnitor_eqToIso, isoProd_eqToIso]
  rw [PrelaxFunctor.map₂Iso_eqToIso]
  simp only [triLeftUnitorComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerRightIso_hom, eqToIso.hom, eqToIso.inv,
    bicategoricalComp, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerRight_iso,
    Bicategory.Strict.associator_eqToIso, Bicategory.whiskerLeft_eqToHom,
    Bicategory.eqToHom_whiskerRight, eqToHom_trans,
    Category.id_comp, Category.comp_id, id_whiskerRight]

set_option backward.isDefEq.respectTransparency false in
/-- The actual Gray-induced right-unitor-compositor endpoints are equality transport. -/
private theorem rUnitSrc_eq_rUnitTgt (f : a ⟶ b) (g : b ⟶ c) :
    letI := toTricategoryData B;
    rUnitSrc f g = rUnitTgt f g := by
  let := toTricategoryData B
  simp only [rUnitSrc, rUnitTgt, toTricategoryData_rUnit₂Inv, toTricategoryData_assoc₂,
    whiskerLeft₂, toTricategoryStruct_comp_map, whiskerR_id₂,
    Bicategory.Strict.id_comp, grayWhiskerL_eqToHom, eqToHom_trans]

/-- Private Gray-induced right-unitor-compositor: the `rUnitSrc` 2-cell is
isomorphic to the `rUnitTgt` 2-cell, via `eqToIso` of `rUnitSrc_eq_rUnitTgt`.
Exact `TricategoryCells.rightUnitorComp` orientation
`rUnitSrc f g ≅ rUnitTgt f g`. -/
private noncomputable def triRightUnitorComp (f : a ⟶ b) (g : b ⟶ c) :
    letI := toTricategoryData B;
    rUnitSrc f g ≅ rUnitTgt f g :=
  letI := toTricategoryData B;
  eqToIso (rUnitSrc_eq_rUnitTgt f g)


set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the actual Gray-induced right-unitor compositor. -/
private theorem triRightUnitorComp_naturality {f f' : a ⟶ b} {g g' : b ⟶ c}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') :
    letI := toTricategoryData B;
    (u₁ ⊗ₜ u₂) ◁ (triRightUnitorComp f' g').hom ≫ rUnitTgtNat u₁ u₂ =
    rUnitSrcNat u₁ u₂ ≫ (triRightUnitorComp f g).hom ▷
      (u₁ ⊗ₜ (u₂ ▷ₜ 𝟙 c)) := by
  let := toTricategoryData B
  have h₁ := grayCompEqToHomLeft u₁ u₂ (eqToHom (Category.comp_id g').symm)
    (rfl : f' = f')
  have h₂ := grayCompEqToHomRight (𝟙 f) u₁ (u₂ ▷ₜ 𝟙 c) (Category.comp_id g).symm
  simp only [eqToHom_refl] at h₁
  simp only [rUnitSrcNat, rUnitTgtNat, squareTensorLeft,
    grayRUnitInvNat_eqToIso, grayAssocNat_eqToIso,
    toTricategoryData_rUnit₂Inv, toTricategoryData_assoc₂, grayDataComp_eq,
    h₁, h₂, grayRightLeftUnitor_eqToIso, isoProd_eqToIso]
  rw [PrelaxFunctor.map₂Iso_eqToIso]
  simp only [triRightUnitorComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerRightIso_hom, eqToIso.hom, eqToIso.inv,
    bicategoricalComp, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerRight_iso,
    Bicategory.Strict.associator_eqToIso, Bicategory.whiskerLeft_eqToHom,
    Bicategory.eqToHom_whiskerRight, eqToHom_trans,
    Category.id_comp, Category.comp_id, id_whiskerRight]

/-- Every Gray-category carries tricategory cells over its `toTricategoryData`:
the four private Gray-induced modifications above, in the exact
`TricategoryCells` orientations. The definitions below prove K5 and the two unit equations and
package the full `Tricategory`; the bundled collection of Gray-categories is not built here. -/
@[instance_reducible] noncomputable def toTricategoryCells (B : Type u) [GrayCategory.{x, w, v} B] :
    TricategoryCells.{x, w, v, u} B where
  __ := toTricategoryData B
  pentagonator := fun f g h i => eqToIso (by exact pentSrc_eq_pentTgt f g h i)
  pentagonator_naturality := fun u₁ u₂ u₃ u₄ =>
    by exact triPentagonator_naturality u₁ u₂ u₃ u₄
  unitor := fun f g => eqToIso (by exact unitSrc_eq_id f g)
  unitor_naturality := fun u₁ u₂ => by exact triUnitor_naturality u₁ u₂
  leftUnitorComp := fun f g => eqToIso (by exact lUnitSrc_eq_lUnitTgt f g)
  leftUnitorComp_naturality := fun u₁ u₂ => by exact triLeftUnitorComp_naturality u₁ u₂
  rightUnitorComp := fun f g => eqToIso (by exact rUnitSrc_eq_rUnitTgt f g)
  rightUnitorComp_naturality := fun u₁ u₂ => by exact triRightUnitorComp_naturality u₁ u₂

@[simp]
theorem toTricategoryCells_toTricategoryData :
    (toTricategoryCells B).toTricategoryData = toTricategoryData B :=
  rfl

private theorem toTricategoryCells_pentagonator {d e : B} (f : a ⟶ b) (g : b ⟶ c)
    (h : c ⟶ d) (i : d ⟶ e) :
    (toTricategoryCells B).pentagonator f g h i = triPentagonator f g h i :=
  rfl

private theorem toTricategoryCells_unitor (f : a ⟶ b) (g : b ⟶ c) :
    (toTricategoryCells B).unitor f g = triUnitor f g :=
  rfl

private theorem toTricategoryCells_leftUnitorComp (f : a ⟶ b) (g : b ⟶ c) :
    (toTricategoryCells B).leftUnitorComp f g = triLeftUnitorComp f g :=
  rfl

private theorem toTricategoryCells_rightUnitorComp (f : a ⟶ b) (g : b ⟶ c) :
    (toTricategoryCells B).rightUnitorComp f g = triRightUnitorComp f g :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The induced left whiskering strictly preserves composition of 2-cells. -/
private theorem grayWhiskerLeftCompSource_eq (f : a ⟶ b)
    {X Y Z : b ⟶ c} (u : X ⟶ Y) (v : Y ⟶ Z) :
    letI := toTricategoryData B;
    f ◁ₜ (u ≫ v) = (f ◁ₜ u) ≫ (f ◁ₜ v) := by
  let := toTricategoryData B
  simp only [whiskerLeft₂, toTricategoryStruct_comp_map, whiskerR_id₂,
    Bicategory.Strict.id_comp, whiskerL_comp₂]

set_option backward.isDefEq.respectTransparency false in
/-- The actual left-whiskering compositor retains its mapped unit cap and structural tensorator. -/
private theorem grayWhiskerLeftComp_eqToIso (f : a ⟶ b)
    {X Y Z : b ⟶ c} (u : X ⟶ Y) (v : Y ⟶ Z) :
    letI := toTricategoryData B;
    whiskerLeftComp f u v = eqToIso (grayWhiskerLeftCompSource_eq f u v) := by
  let := toTricategoryData B
  have hInput : (λ_ (𝟙 f)).symm.prod (Iso.refl (u ≫ v)) =
      eqToIso (congrArg₂ Prod.mk (Bicategory.Strict.id_comp (𝟙 f)).symm
        (rfl : u ≫ v = u ≫ v)) := by
    rw [Bicategory.Strict.leftUnitor_eqToIso]
    exact isoProd_eqToIso (Bicategory.Strict.id_comp (𝟙 f)).symm rfl
  have hComp := grayCompEqToHomLeft (𝟙 f) u v (rfl : f = f)
  simp only [eqToHom_refl] at hComp
  change (compPseudofunctor a b c).map₂Iso
      ((λ_ (𝟙 f)).symm.prod (Iso.refl (u ≫ v))) ≪≫
    (compPseudofunctor a b c).mapComp
      (a := (f, X)) (b := (f, Y)) (c := (f, Z)) (𝟙 f, u) (𝟙 f, v) = _
  rw [hInput, PrelaxFunctor.map₂Iso_eqToIso, hComp]
  apply Iso.ext
  simp only [Iso.trans_hom, eqToIso.hom, eqToHom_trans]

set_option backward.isDefEq.respectTransparency false in
/-- The induced right whiskering strictly preserves composition of 2-cells. -/
private theorem grayWhiskerRightCompSource_eq {X Y Z : a ⟶ b}
    (u : X ⟶ Y) (v : Y ⟶ Z) (h : b ⟶ c) :
    letI := toTricategoryData B;
    (u ≫ v) ▷ₜ h = (u ▷ₜ h) ≫ (v ▷ₜ h) := by
  let := toTricategoryData B
  simp only [whiskerRight₂, toTricategoryStruct_comp_map, whiskerL_id₂,
    Bicategory.Strict.comp_id, whiskerR_comp₂]

set_option backward.isDefEq.respectTransparency false in
/-- The actual right-whiskering compositor retains its mapped unit cap and structural tensorator. -/
private theorem grayWhiskerRightComp_eqToIso {X Y Z : a ⟶ b}
    (u : X ⟶ Y) (v : Y ⟶ Z) (h : b ⟶ c) :
    letI := toTricategoryData B;
    whiskerRightComp u v h = eqToIso (grayWhiskerRightCompSource_eq u v h) := by
  let := toTricategoryData B
  have hInput : (Iso.refl (u ≫ v)).prod (λ_ (𝟙 h)).symm =
      eqToIso (congrArg₂ Prod.mk (rfl : u ≫ v = u ≫ v)
        (Bicategory.Strict.id_comp (𝟙 h)).symm) := by
    rw [Bicategory.Strict.leftUnitor_eqToIso]
    exact isoProd_eqToIso rfl (Bicategory.Strict.id_comp (𝟙 h)).symm
  have hComp := grayCompEqToHomRight u v (𝟙 h) (rfl : h = h)
  simp only [eqToHom_refl] at hComp
  change (compPseudofunctor a b c).map₂Iso
      ((Iso.refl (u ≫ v)).prod (λ_ (𝟙 h)).symm) ≪≫
    (compPseudofunctor a b c).mapComp
      (a := (X, h)) (b := (Y, h)) (c := (Z, h)) (u, 𝟙 h) (v, 𝟙 h) = _
  rw [hInput, PrelaxFunctor.map₂Iso_eqToIso, hComp]
  apply Iso.ext
  simp only [Iso.trans_hom, eqToIso.hom, eqToHom_trans]

set_option backward.isDefEq.respectTransparency false in
/-- The actual left action on 3-isomorphisms preserves equality transport. -/
private theorem grayWhiskerLeftIso₃_eqToIso (f : a ⟶ b)
    {g h : b ⟶ c} {η θ : g ⟶ h} (p : η = θ) :
    letI := toTricategoryCells B;
    TricategoryCells.whiskerLeftIso₃ f (eqToIso p) =
      eqToIso (congrArg (fun Γ => f ◁ₜ Γ) p) := by
  let := toTricategoryCells B
  subst p
  apply Iso.ext
  change (compPseudofunctor a b c).map₂
      (𝟙 ((𝟙 f, η) : (f, g) ⟶ (f, h))) =
    𝟙 ((compPseudofunctor a b c).map ((𝟙 f, η) : (f, g) ⟶ (f, h)))
  exact (compPseudofunctor a b c).map₂_id ((𝟙 f, η) : (f, g) ⟶ (f, h))

set_option backward.isDefEq.respectTransparency false in
/-- The actual right action on 3-isomorphisms preserves equality transport. -/
private theorem grayWhiskerRightIso₃_eqToIso {f g : a ⟶ b}
    {η θ : f ⟶ g} (p : η = θ) (h : b ⟶ c) :
    letI := toTricategoryCells B;
    TricategoryCells.whiskerRightIso₃ (eqToIso p) h =
      eqToIso (congrArg (fun Γ => Γ ▷ₜ h) p) := by
  let := toTricategoryCells B
  subst p
  apply Iso.ext
  change (compPseudofunctor a b c).map₂
      (𝟙 ((η, 𝟙 h) : (f, h) ⟶ (g, h))) =
    𝟙 ((compPseudofunctor a b c).map ((η, 𝟙 h) : (f, h) ⟶ (g, h)))
  exact (compPseudofunctor a b c).map₂_id ((η, 𝟙 h) : (f, h) ⟶ (g, h))

set_option backward.isDefEq.respectTransparency false in
/-- Middle-slot associator naturality is the actual forward constructor's equality transport. -/
private theorem grayAssocNatM_eqToIso {d : B} (f : a ⟶ b)
    {g g' : b ⟶ c} (η : g ⟶ g') (h : c ⟶ d) :
    letI := toTricategoryData B;
    assocNatM f η h = eqToIso (triAssocNaturality_eq a b c d
      (X := (f, g, h)) (Y := (f, g', h)) (𝟙 f, η, 𝟙 h)) :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The left-slot naturality boundary includes the actual inner unit comparison. -/
private theorem grayAssocNatLSource_eq {d : B} {f f' : a ⟶ b}
    (η : f ⟶ f') (g : b ⟶ c) (h : c ⟶ d) :
    letI := toTricategoryData B;
    ((η ▷ₜ g) ▷ₜ h) ≫ α_ₜ f' g h =
      α_ₜ f g h ≫ (η ▷ₜ (g ≫ h)) := by
  let := toTricategoryData B
  exact (triAssocNaturality_eq a b c d
    (X := (f, g, h)) (Y := (f', g, h)) (η, 𝟙 g, 𝟙 h)).trans
    (congrArg (fun q : (g ≫ h) ⟶ (g ≫ h) =>
      α_ₜ f g h ≫ (compPseudofunctor a b d).map
        ((η, q) : (f, g ≫ h) ⟶ (f', g ≫ h)))
      (triCompMapId_eq (g, h)))

set_option backward.isDefEq.respectTransparency false in
/-- Left-slot naturality retains the mapped inner unit comparison before its strict transport. -/
private theorem grayAssocNatL_eqToIso {d : B} {f f' : a ⟶ b}
    (η : f ⟶ f') (g : b ⟶ c) (h : c ⟶ d) :
    letI := toTricategoryData B;
    assocNatL η g h = eqToIso (grayAssocNatLSource_eq η g h) := by
  let := toTricategoryData B
  have hInput : (Iso.refl η).prod (whiskerRightId g h) =
      eqToIso (congrArg₂ Prod.mk (rfl : η = η) (triCompMapId_eq (g, h))) := by
    change (Iso.refl η).prod ((compPseudofunctor b c d).mapId (g, h)) = _
    exact isoProd_eqToIso rfl (triCompMapId_eq (g, h))
  change assocNat η (𝟙 g) (𝟙 h) ≪≫
      whiskerLeftIso (α_ₜ f g h)
        ((compPseudofunctor a b d).map₂Iso (a := (f, g ≫ h)) (b := (f', g ≫ h))
          ((Iso.refl η).prod (whiskerRightId g h))) = _
  rw [grayAssocNat_eqToIso, hInput, PrelaxFunctor.map₂Iso_eqToIso]
  apply Iso.ext
  simp only [Iso.trans_hom, whiskerLeftIso_hom, eqToIso.hom,
    Bicategory.whiskerLeft_eqToHom, eqToHom_trans]

set_option backward.isDefEq.respectTransparency false in
/-- The right-slot naturality boundary includes the inverse actual inner unit comparison. -/
private theorem grayAssocNatRSource_eq {d : B} (f : a ⟶ b) (g : b ⟶ c)
    {h h' : c ⟶ d} (η : h ⟶ h') :
    letI := toTricategoryData B;
    ((f ≫ g) ◁ₜ η) ≫ α_ₜ f g h' =
      α_ₜ f g h ≫ (f ◁ₜ (g ◁ₜ η)) := by
  let := toTricategoryData B
  exact (congrArg (fun q : (f ≫ g) ⟶ (f ≫ g) =>
    (compPseudofunctor a c d).map ((q, η) : (f ≫ g, h) ⟶ (f ≫ g, h')) ≫ α_ₜ f g h')
    (triCompMapId_eq (f, g)).symm).trans
    (triAssocNaturality_eq a b c d
      (X := (f, g, h)) (Y := (f, g, h')) (𝟙 f, 𝟙 g, η))

set_option backward.isDefEq.respectTransparency false in
/-- Right-slot naturality retains the inverse mapped inner unit comparison
before strict transport. -/
private theorem grayAssocNatR_eqToIso {d : B} (f : a ⟶ b) (g : b ⟶ c)
    {h h' : c ⟶ d} (η : h ⟶ h') :
    letI := toTricategoryData B;
    assocNatR f g η = eqToIso (grayAssocNatRSource_eq f g η) := by
  let := toTricategoryData B
  have hInput : (whiskerRightId f g).prod (Iso.refl η) =
      eqToIso (congrArg₂ Prod.mk (triCompMapId_eq (f, g)) (rfl : η = η)) := by
    change ((compPseudofunctor a b c).mapId (f, g)).prod (Iso.refl η) = _
    exact isoProd_eqToIso (triCompMapId_eq (f, g)) rfl
  change whiskerRightIso
      (((compPseudofunctor a c d).map₂Iso (a := (f ≫ g, h)) (b := (f ≫ g, h'))
        ((whiskerRightId f g).prod (Iso.refl η))).symm)
      (α_ₜ f g h') ≪≫ assocNat (𝟙 f) (𝟙 g) η = _
  rw [hInput, PrelaxFunctor.map₂Iso_eqToIso, grayAssocNat_eqToIso]
  apply Iso.ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, eqToIso.hom,
    eqToIso.inv, Bicategory.eqToHom_whiskerRight, eqToHom_trans]

set_option backward.isDefEq.respectTransparency false in
/-- The actual second-unit pastings agree by the checked structural constraint transports. -/
private theorem triUnitLeft {d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    letI := toTricategoryCells B;
    TricategoryCells.unit₂Left f g h = TricategoryCells.unit₂Right f g h := by
  let := toTricategoryCells B
  simp only [TricategoryCells.unit₂Left, TricategoryCells.unit₂Right,
    TricategoryCells.unitorWhiskerRight, TricategoryCells.leftUnitorCompWhiskerLeft,
    TricategoryCells.whiskerRightComp₃_eq, toTricategoryCells_pentagonator,
    TricategoryStruct.whiskerRightComp₃_eq,
    toTricategoryCells_unitor, toTricategoryCells_leftUnitorComp,
    triPentagonator, triUnitor, triLeftUnitorComp,
    grayWhiskerLeftComp_eqToIso, grayWhiskerRightComp_eqToIso,
    grayWhiskerLeftIso₃_eqToIso, grayWhiskerRightIso₃_eqToIso,
    grayAssocNatM_eqToIso, grayAssocNatL_eqToIso,
    whiskerRightId, toTricategoryStruct_comp_mapId]
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv,
    eqToIso.hom, eqToIso.inv,
    bicategoricalComp, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.left_iso,
    BicategoricalCoherence.right_iso,
    Bicategory.Strict.associator_eqToIso, Bicategory.Strict.leftUnitor_eqToIso,
    Bicategory.Strict.rightUnitor_eqToIso, Bicategory.whiskerLeft_eqToHom,
    Bicategory.eqToHom_whiskerRight, eqToHom_trans,
    Category.id_comp, Category.comp_id, id_whiskerRight]

set_option backward.isDefEq.respectTransparency false in
/-- The actual third-unit pastings agree by the checked structural constraint transports. -/
private theorem triUnitRight {d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    letI := toTricategoryCells B;
    TricategoryCells.unit₃Left f g h = TricategoryCells.unit₃Right f g h := by
  let := toTricategoryCells B
  simp only [TricategoryCells.unit₃Left, TricategoryCells.unit₃Right,
    TricategoryCells.unitorWhiskerLeft, TricategoryCells.rightUnitorCompWhiskerRight,
    TricategoryCells.whiskerLeftComp₃_eq, toTricategoryCells_pentagonator,
    TricategoryStruct.whiskerLeftComp₃_eq,
    toTricategoryCells_unitor, toTricategoryCells_rightUnitorComp,
    triPentagonator, triUnitor, triRightUnitorComp,
    grayWhiskerLeftComp_eqToIso, grayWhiskerRightComp_eqToIso,
    grayWhiskerLeftIso₃_eqToIso, grayWhiskerRightIso₃_eqToIso,
    grayAssocNatM_eqToIso, grayAssocNatR_eqToIso,
    whiskerLeftId, toTricategoryStruct_comp_mapId]
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv,
    eqToIso.hom, eqToIso.inv,
    bicategoricalComp, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.left_iso,
    BicategoricalCoherence.right_iso,
    Bicategory.Strict.associator_eqToIso, Bicategory.Strict.leftUnitor_eqToIso,
    Bicategory.Strict.rightUnitor_eqToIso, Bicategory.whiskerLeft_eqToHom,
    Bicategory.eqToHom_whiskerRight, eqToHom_trans,
    Category.id_comp, Category.comp_id, id_whiskerRight]

set_option backward.isDefEq.respectTransparency false in
/-- The actual five-object coherence pastings agree, retaining all mapped
structural constraint cells. -/
private theorem triK5 {d e z : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d)
    (i : d ⟶ e) (j : e ⟶ z) :
    letI := toTricategoryCells B;
    TricategoryCells.k5Left f g h i j = TricategoryCells.k5Right f g h i j := by
  let := toTricategoryCells B
  simp only [TricategoryCells.k5Left, TricategoryCells.k5Right,
    TricategoryCells.pentagonatorWhiskerLeft, TricategoryCells.pentagonatorWhiskerRight,
    TricategoryCells.whiskerLeftComp₃_eq, TricategoryCells.whiskerRightComp₃_eq,
    TricategoryStruct.whiskerLeftComp₃_eq, TricategoryStruct.whiskerRightComp₃_eq,
    toTricategoryCells_pentagonator, triPentagonator,
    grayWhiskerLeftComp_eqToIso, grayWhiskerRightComp_eqToIso,
    grayWhiskerLeftIso₃_eqToIso, grayWhiskerRightIso₃_eqToIso,
    grayAssocNatM_eqToIso, grayAssocNatL_eqToIso, grayAssocNatR_eqToIso]
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv,
    eqToIso.hom, eqToIso.inv,
    bicategoricalComp, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso,
    Bicategory.Strict.associator_eqToIso,
    Bicategory.whiskerLeft_eqToHom,
    Bicategory.eqToHom_whiskerRight, eqToHom_trans,
    Category.id_comp, Category.comp_id, id_whiskerRight]

/-- Every Gray-category carries a full tricategory structure over its
`toTricategoryCells`: the private Gray-induced `K₅` equality `triK5` and the
reused private unit equalities `triUnitLeft`/`triUnitRight`, in the exact
`Tricategory.k5`/`unit_left`/`unit_right` orientations
(`k5Left = k5Right` on five 1-cells, `unit₂Left = unit₂Right`,
`unit₃Left = unit₃Right` on three 1-cells). Depends on the full Gray laws
(strict outer/hom coherence, whiskering 2-functor laws, and all nine
tensorator clauses). Nonclaims: not the bundled collection of Gray-categories,
comparison with Gray enrichment, Yoneda, tensor/unit/internal-hom, or Gray coherence. -/
@[instance_reducible] noncomputable def toTricategory (B : Type u) [GrayCategory.{x, w, v} B] :
    Tricategory.{x, w, v, u} B where
  __ := toTricategoryCells B
  k5 := by
    intro a b c d e z f g h i j
    exact triK5 f g h i j
  unit_left := by
    intro a b c d f g h
    exact triUnitLeft f g h
  unit_right := by
    intro a b c d f g h
    exact triUnitRight f g h

@[simp]
theorem toTricategory_toTricategoryCells :
    (toTricategory B).toTricategoryCells = toTricategoryCells B :=
  rfl

end GrayCategory

end CategoryTheory
