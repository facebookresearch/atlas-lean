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

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Strict
public import Mathlib.CategoryTheory.Bicategory.Strict.Basic
public import MathlibExt.CategoryTheory.Iso

/-!
# Native hom constraints under a strict pseudofunctor

Strict comparison isomorphisms are equality transports. Removing these
transports gives heterogeneous equalities for the images of whiskerings,
associators, and unitors. The target bicategory need not be strict; the
results compare the whole associator and unitor isomorphisms as well as
their forward and inverse morphisms.
-/

@[expose] public section

namespace CategoryTheory.Pseudofunctor

open Category Bicategory

universe wA vA uA wB vB uB wC uC

/-- Exact endpoint transport changes no value of the transported arrow. -/
private theorem transportSandwichHEq {C : Type uC} [Category.{wC} C]
    {p q p' q' : C} (t : p' ⟶ q') (hp : p = p') (hq : q = q') :
    HEq (eqToHom hp ≫ t ≫ eqToHom hq.symm) t := by
  cases hp
  cases hq
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

/-- The one-sided transport has the same heterogeneous arrow value. -/
private theorem preTransportHEq {C : Type uC} [Category.{wC} C]
    {p q p' : C} (t : p' ⟶ q) (hp : p = p') : HEq (eqToHom hp ≫ t) t := by
  cases hp
  simp only [eqToHom_refl, Category.id_comp]
  rfl

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {B : Type uB} [Bicategory.{wB, vB} B]

namespace IsStrict

variable {P : A ⥤ᵖ B} (H : P.IsStrict)

include H

/-- Actual left whiskering is preserved after removing the strict local compositor bookends. -/
theorem map₂_whiskerLeft_heq {a b c : A} (f : a ⟶ b)
    {g h : b ⟶ c} (Γ : g ⟶ h) :
    HEq (P.map₂ (f ◁ Γ)) (P.map f ◁ P.map₂ Γ) := by
  have e := P.map₂_whisker_left f Γ
  simp only [H.mapComp_eq, eqToIso] at e
  exact (heq_of_eq e).trans
    (transportSandwichHEq (P.map f ◁ P.map₂ Γ) (H.map_comp f g) (H.map_comp f h))

/-- Actual right whiskering is preserved by the same native local law. -/
theorem map₂_whiskerRight_heq {a b c : A} {f g : a ⟶ b}
    (Γ : f ⟶ g) (h : b ⟶ c) :
    HEq (P.map₂ (Γ ▷ h)) (P.map₂ Γ ▷ P.map h) := by
  have e := P.map₂_whisker_right Γ h
  simp only [H.mapComp_eq, eqToIso] at e
  exact (heq_of_eq e).trans
    (transportSandwichHEq (P.map₂ Γ ▷ P.map h) (H.map_comp f h) (H.map_comp g h))

/-- The forward associator 2-cell is preserved after removing equality transports. -/
theorem map₂_associator_heq {a b c d : A}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    HEq (P.map₂ (α_ f g h).hom) (α_ (P.map f) (P.map g) (P.map h)).hom := by
  let hp := (H.map_comp (f ≫ g) h).trans
    (congrArg (fun k => k ≫ P.map h) (H.map_comp f g))
  let hq := (H.map_comp f (g ≫ h)).trans
    (congrArg (fun k => P.map f ≫ k) (H.map_comp g h))
  have e := P.map₂_associator f g h
  simp only [H.mapComp_eq, eqToIso, eqToHom_whiskerRight,
    whiskerLeft_eqToHom, eqToHom_trans, eqToHom_trans_assoc] at e
  change P.map₂ (α_ f g h).hom =
    eqToHom hp ≫ (α_ (P.map f) (P.map g) (P.map h)).hom ≫ eqToHom hq.symm at e
  exact (heq_of_eq e).trans (transportSandwichHEq _ hp hq)

/-- The entire associator Iso is preserved at its two explicitly compared endpoints. -/
theorem map₂Iso_associator_heq {a b c d : A}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    HEq (P.map₂Iso (α_ f g h)) (α_ (P.map f) (P.map g) (P.map h)) := by
  let hp := (H.map_comp (f ≫ g) h).trans
    (congrArg (fun k => k ≫ P.map h) (H.map_comp f g))
  let hq := (H.map_comp f (g ≫ h)).trans
    (congrArg (fun k => P.map f ≫ k) (H.map_comp g h))
  exact CategoryTheory.heq_iso_of_hom hp hq (H.map₂_associator_heq f g h)

/-- The chosen inverse associator follows from whole-Iso preservation. -/
theorem map₂_associatorInv_heq {a b c d : A}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    HEq (P.map₂ (α_ f g h).inv) (α_ (P.map f) (P.map g) (P.map h)).inv := by
  let hp := (H.map_comp (f ≫ g) h).trans
    (congrArg (fun k => k ≫ P.map h) (H.map_comp f g))
  let hq := (H.map_comp f (g ≫ h)).trans
    (congrArg (fun k => P.map f ≫ k) (H.map_comp g h))
  exact CategoryTheory.heq_iso_inv hp hq (H.map₂Iso_associator_heq f g h)

/-- The actual forward hom left unitor follows from the native unit law. -/
theorem map₂_leftUnitor_heq {a b : A} (f : a ⟶ b) :
    HEq (P.map₂ (λ_ f).hom) (λ_ (P.map f)).hom := by
  let hp := (H.map_comp (𝟙 a) f).trans
    (congrArg (fun k => k ≫ P.map f) (H.map_id a))
  have e := P.map₂_left_unitor f
  simp only [H.mapComp_eq, H.mapId_eq, eqToIso, eqToHom_whiskerRight,
    eqToHom_trans_assoc] at e
  change P.map₂ (λ_ f).hom = eqToHom hp ≫ (λ_ (P.map f)).hom at e
  exact (heq_of_eq e).trans (preTransportHEq _ hp)

/-- Both given directions of the hom left-unitor Iso are retained. -/
theorem map₂Iso_leftUnitor_heq {a b : A} (f : a ⟶ b) :
    HEq (P.map₂Iso (λ_ f)) (λ_ (P.map f)) := by
  let hp := (H.map_comp (𝟙 a) f).trans
    (congrArg (fun k => k ≫ P.map f) (H.map_id a))
  exact CategoryTheory.heq_iso_of_hom hp rfl (H.map₂_leftUnitor_heq f)

/-- The hom left-unitor inverse is projected from its whole preserved Iso. -/
theorem map₂_leftUnitorInv_heq {a b : A} (f : a ⟶ b) :
    HEq (P.map₂ (λ_ f).inv) (λ_ (P.map f)).inv := by
  let hp := (H.map_comp (𝟙 a) f).trans
    (congrArg (fun k => k ≫ P.map f) (H.map_id a))
  exact CategoryTheory.heq_iso_inv hp rfl (H.map₂Iso_leftUnitor_heq f)

/-- The actual forward hom right unitor follows from the other native unit law. -/
theorem map₂_rightUnitor_heq {a b : A} (f : a ⟶ b) :
    HEq (P.map₂ (ρ_ f).hom) (ρ_ (P.map f)).hom := by
  let hp := (H.map_comp f (𝟙 b)).trans
    (congrArg (fun k => P.map f ≫ k) (H.map_id b))
  have e := P.map₂_right_unitor f
  simp only [H.mapComp_eq, H.mapId_eq, eqToIso, whiskerLeft_eqToHom,
    eqToHom_trans_assoc] at e
  change P.map₂ (ρ_ f).hom = eqToHom hp ≫ (ρ_ (P.map f)).hom at e
  exact (heq_of_eq e).trans (preTransportHEq _ hp)

/-- Both given directions of the hom right-unitor Iso are retained. -/
theorem map₂Iso_rightUnitor_heq {a b : A} (f : a ⟶ b) :
    HEq (P.map₂Iso (ρ_ f)) (ρ_ (P.map f)) := by
  let hp := (H.map_comp f (𝟙 b)).trans
    (congrArg (fun k => P.map f ≫ k) (H.map_id b))
  exact CategoryTheory.heq_iso_of_hom hp rfl (H.map₂_rightUnitor_heq f)

/-- The hom right-unitor inverse is projected from its whole preserved Iso. -/
theorem map₂_rightUnitorInv_heq {a b : A} (f : a ⟶ b) :
    HEq (P.map₂ (ρ_ f).inv) (ρ_ (P.map f)).inv := by
  let hp := (H.map_comp f (𝟙 b)).trans
    (congrArg (fun k => P.map f ≫ k) (H.map_id b))
  exact CategoryTheory.heq_iso_inv hp rfl (H.map₂Iso_rightUnitor_heq f)

end IsStrict

end CategoryTheory.Pseudofunctor
