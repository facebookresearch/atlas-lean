/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.Limits.Shapes.RelativeWalkingSpan
import Mathlib.CategoryTheory.Types.Basic

/-!
# Clients of spans with two anchors

The span of types `Bool ← Bool × Bool → Bool` has different anchors. Swapping the factors is an
isomorphism of carriers that exchanges the anchors, so it is an isomorphism onto the span with
exchanged anchors and not an automorphism. Complementing both coordinates is a map over the
nonidentity base map `not` preserving the diagonal. Functors may change universes, and the
colimit descent clients keep independent universes for the indexing category.
-/

set_option autoImplicit false
noncomputable section

open CategoryTheory Limits

universe w t v u

namespace MathlibExtTest.CategoryTheory.Limits.Shapes.RelativeWalkingSpanTests

/-- The span `Bool ← Bool × Bool → Bool` by the two projections. -/
def pairSpan : RelativeWalkingSpan (Bool : Type) where
  carrier := Bool × Bool
  source := ↾Prod.fst
  target := ↾Prod.snd

/-- The span `Bool ← Bool × Bool → Bool` with the two projections exchanged. -/
def flipSpan : RelativeWalkingSpan (Bool : Type) where
  carrier := Bool × Bool
  source := ↾Prod.snd
  target := ↾Prod.fst

/-- The diagonal span, with both anchors the identity of `Bool`. -/
def diagSpan : RelativeWalkingSpan (Bool : Type) where
  carrier := Bool
  source := 𝟙 Bool
  target := 𝟙 Bool

example : pairSpan.source ≠ pairSpan.target := by
  intro h
  have h' := types_congr_hom h (false, true)
  change false = true at h'
  exact Bool.false_ne_true h'

/-- The swap of the two factors of `Bool × Bool`. -/
def swapIso : (Bool × Bool : Type) ≅ (Bool × Bool : Type) where
  hom := ↾Prod.swap
  inv := ↾Prod.swap

-- Swapping the factors breaks the first anchor equation of `pairSpan`.
example : swapIso.hom ≫ pairSpan.source ≠ pairSpan.source := by
  intro h
  have h' := types_congr_hom h (false, true)
  change true = false at h'
  exact Bool.false_ne_true h'.symm

/-- The swap as an isomorphism of spans `pairSpan ≅ flipSpan`. -/
def pairFlipIso : pairSpan ≅ flipSpan :=
  RelativeWalkingSpan.isoMk swapIso rfl rfl

example : pairFlipIso.inv.carrierMap = ↾Prod.swap := rfl

example : pairFlipIso.hom ≫ pairFlipIso.inv = 𝟙 pairSpan := pairFlipIso.hom_inv_id

/-- The diagonal `Bool ⟶ Bool × Bool` as a morphism `diagSpan ⟶ pairSpan`. -/
def diagHom : diagSpan ⟶ pairSpan where
  carrierMap := ↾(fun b => (b, b))
  source_comm := rfl
  target_comm := rfl

-- Composition of span morphisms is composition of carrier maps.
example : (diagHom ≫ pairFlipIso.hom).carrierMap = ↾(fun b => (b, b)) := rfl

example : (diagHom ≫ 𝟙 pairSpan) = diagHom := Category.comp_id _

example : (𝟙 pairSpan : pairSpan ⟶ pairSpan).carrierMap = 𝟙 (Bool × Bool) :=
  RelativeWalkingSpan.id_carrierMap pairSpan

/-- The diagonal section of `pairSpan`. -/
def pairReflexive : pairSpan.Reflexive where
  diagonal := ↾(fun b => (b, b))
  diagonal_source := rfl
  diagonal_target := rfl

/-- The diagonal section of `diagSpan`. -/
def diagReflexive : diagSpan.Reflexive where
  diagonal := 𝟙 Bool
  diagonal_source := Category.id_comp _
  diagonal_target := Category.id_comp _

/-- Complementing both coordinates: a map `pairSpan.Map pairSpan (↾not)` over `not`. -/
def complementMap : pairSpan.Map pairSpan (↾not) where
  carrierMap := ↾(fun p => (!p.1, !p.2))
  source_comm := rfl
  target_comm := rfl

theorem complementMap_preservesReflexive :
    complementMap.PreservesReflexive pairReflexive pairReflexive :=
  rfl

example : (complementMap.comp complementMap).carrierMap (false, true) = (false, true) := rfl

example :
    (complementMap.comp complementMap).PreservesReflexive pairReflexive pairReflexive :=
  RelativeWalkingSpan.Map.PreservesReflexive.comp complementMap_preservesReflexive
    complementMap_preservesReflexive

example : (RelativeWalkingSpan.Map.ofHom diagHom).PreservesReflexive diagReflexive pairReflexive :=
  (RelativeWalkingSpan.Map.preservesReflexive_ofHom_iff diagHom _ _).mpr (by ext; rfl)

-- Diagonal sections are morphisms out of the span with identity anchors.
example : (RelativeWalkingSpan.reflexiveEquivHom pairSpan pairReflexive).carrierMap (true) =
    (true, true) :=
  rfl

example (f : RelativeWalkingSpan.refl (Bool : Type) ⟶ pairSpan) :
    RelativeWalkingSpan.reflexiveEquivHom pairSpan
      ((RelativeWalkingSpan.reflexiveEquivHom pairSpan).symm f) = f :=
  (RelativeWalkingSpan.reflexiveEquivHom pairSpan).apply_symm_apply f

-- The diagonal of `flipSpan` transported along the inverse swap is the diagonal of `pairSpan`.
example : (RelativeWalkingSpan.reflexiveEquivHom pairSpan).symm
    (RelativeWalkingSpan.reflexiveEquivHom flipSpan
      ⟨↾(fun b => (b, b)), rfl, rfl⟩ ≫ pairFlipIso.inv) = pairReflexive :=
  rfl

example : (RelativeWalkingSpan.Map.id pairSpan).PreservesReflexive pairReflexive pairReflexive :=
  RelativeWalkingSpan.Map.PreservesReflexive.id pairReflexive

-- Functors may change universes; `mapFunctor` carries isomorphisms with their inverses.
example : (pairSpan.map uliftFunctor.{1}).carrier = ULift.{1} (Bool × Bool) := rfl

example : ((RelativeWalkingSpan.mapFunctor uliftFunctor.{1}).mapIso pairFlipIso).inv.carrierMap =
    uliftFunctor.{1}.map (↾Prod.swap) :=
  rfl

example : (complementMap.map uliftFunctor.{1}).PreservesReflexive
    (pairReflexive.map uliftFunctor.{1}) (pairReflexive.map uliftFunctor.{1}) :=
  RelativeWalkingSpan.Map.PreservesReflexive.map complementMap_preservesReflexive _

section General

variable {C : Type u} [Category.{v} C] {C' : Type*} [Category C'] {X Y : C}

example (D E : RelativeWalkingSpan X) (e : D.carrier ≅ E.carrier)
    (hs : e.hom ≫ E.source = D.source) (ht : e.hom ≫ E.target = D.target) :
    (RelativeWalkingSpan.isoMk e hs ht).inv.carrierMap ≫ D.source = E.source :=
  (RelativeWalkingSpan.isoMk e hs ht).inv.source_comm

example (D : RelativeWalkingSpan X) (E : RelativeWalkingSpan Y) (f : X ⟶ Y) (a : D.Map E f)
    (rD : D.Reflexive) (rE : E.Reflexive) (h : a.PreservesReflexive rD rE) (F : C ⥤ C') :
    F.map rD.diagonal ≫ F.map a.carrierMap = F.map f ≫ F.map rE.diagonal :=
  RelativeWalkingSpan.Map.PreservesReflexive.map h F

end General

section Colimits

variable {C : Type u} [Category.{v} C] {J : Type w} [Category.{t} J] {X : C}
variable (P : ColimitPresentation J X)

example (E : J ⥤ C) [HasColimit E] (source target : E ⟶ P.diag) (j : J) :
    colimit.ι E j ≫ (RelativeWalkingSpan.ofColimitPresentation P E source target).source =
        source.app j ≫ P.ι.app j ∧
      colimit.ι E j ≫ (RelativeWalkingSpan.ofColimitPresentation P E source target).target =
        target.app j ≫ P.ι.app j :=
  ⟨by simp, by simp⟩

example (E : J ⥤ C) [HasColimit E] (source target : E ⟶ P.diag) (diagonal : P.diag ⟶ E)
    (hs : diagonal ≫ source = 𝟙 P.diag) (ht : diagonal ≫ target = 𝟙 P.diag) (j : J) :
    P.ι.app j ≫
        (RelativeWalkingSpan.ofColimitPresentationReflexive P E source target diagonal hs
          ht).diagonal =
      diagonal.app j ≫ colimit.ι E j := by
  simp

example {E F : J ⥤ C} [HasColimit E] [HasColimit F] {sE tE : E ⟶ P.diag} {sF tF : F ⟶ P.diag}
    (α : E ⟶ F) (hs : α ≫ sF = sE) (ht : α ≫ tF = tE) :
    (RelativeWalkingSpan.ofColimitPresentationHom P α hs ht).carrierMap = colimMap α :=
  RelativeWalkingSpan.ofColimitPresentationHom_carrierMap P α hs ht

example {E F G : J ⥤ C} [HasColimit E] [HasColimit F] [HasColimit G]
    {sE tE : E ⟶ P.diag} {sF tF : F ⟶ P.diag} {sG tG : G ⟶ P.diag}
    (α : E ⟶ F) (β : F ⟶ G) (hsα : α ≫ sF = sE) (htα : α ≫ tF = tE) (hsβ : β ≫ sG = sF)
    (htβ : β ≫ tG = tF) :
    (RelativeWalkingSpan.ofColimitPresentationHom P α hsα htα ≫
        RelativeWalkingSpan.ofColimitPresentationHom P β hsβ htβ).carrierMap =
      colimMap (α ≫ β) := by
  rw [← RelativeWalkingSpan.ofColimitPresentationHom_comp]
  rfl

-- A natural isomorphism of local diagrams compatible with both anchors descends to an
-- isomorphism, with the inverse descended from the inverse.
example {E F : J ⥤ C} [HasColimit E] [HasColimit F] {sE tE : E ⟶ P.diag} {sF tF : F ⟶ P.diag}
    (α : E ≅ F) (hs : α.hom ≫ sF = sE) (ht : α.hom ≫ tF = tE) :
    RelativeWalkingSpan.ofColimitPresentationHom P α.hom hs ht ≫
        RelativeWalkingSpan.ofColimitPresentationHom P α.inv
          (by rw [← hs, Iso.inv_hom_id_assoc]) (by rw [← ht, Iso.inv_hom_id_assoc]) =
      𝟙 _ := by
  rw [← RelativeWalkingSpan.ofColimitPresentationHom_comp]
  simp only [Iso.hom_inv_id]
  exact RelativeWalkingSpan.ofColimitPresentationHom_id P E sE tE

end Colimits

end MathlibExtTest.CategoryTheory.Limits.Shapes.RelativeWalkingSpanTests
