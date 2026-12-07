/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua, Avocado
-/

module

public import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor

/-!
# Extensionality and strictness for pseudofunctors

This file provides extensionality for pseudofunctors and the strict unitality
and associativity laws for pseudofunctor composition.

Mathlib has no extensionality lemma for `Pseudofunctor`, and states none of the
three strictness laws for `Pseudofunctor.comp`. This file adds them.

## Why this is not routine (v4.33)

All three strictness laws are true but fail by `rfl`. The underlying
`PrelaxFunctor`s are equal by `rfl` (hence the `rfl` first argument to `ext'`),
but the `mapId`/`mapComp` isomorphisms differ by one application of functoriality
(`map₂_comp`). On goals mentioning a composite pseudofunctor, `Pseudofunctor.comp`
does not reduce at `instances` transparency, which can disable the simp set.
Every proof below therefore uses `ext` → `Iso.ext` → explicit rewriting and ends
with `rfl`, `Category.id_comp`, `Category.comp_id`, or `map₂_comp_assoc`.
That shape is intentional.

## Main definitions

* `CategoryTheory.Pseudofunctor.ext'`
* `CategoryTheory.Pseudofunctor.comp_assoc`
* `CategoryTheory.Pseudofunctor.id_comp'`
* `CategoryTheory.Pseudofunctor.comp_id'`
-/

@[expose] public section

namespace CategoryTheory.Pseudofunctor

open Bicategory

universe wA wB wC wD vA vB vC vD uA uB uC uD

variable {A : Type uA} [Bicategory.{wA, vA} A] {B : Type uB} [Bicategory.{wB, vB} B]
variable {C : Type uC} [Bicategory.{wC, vC} C] {E : Type uD} [Bicategory.{wD, vD} E]

/-- Extensionality for pseudofunctors.

Once `toPrelaxFunctor` is only propositionally equal, the types of `mapId` and
`mapComp` differ, so their equations must be stated with `HEq`. An all-`Eq`
version does not typecheck. -/
lemma ext' {F₁ F₂ : A ⥤ᵖ E} (hp : F₁.toPrelaxFunctor = F₂.toPrelaxFunctor)
    (hi : ∀ a, HEq (F₁.mapId a) (F₂.mapId a))
    (hc : ∀ {a b c : A} (f : a ⟶ b) (g : b ⟶ c), HEq (F₁.mapComp f g) (F₂.mapComp f g)) :
    F₁ = F₂ := by
  cases F₁
  cases F₂
  cases hp
  congr 1
  · funext a
    exact eq_of_heq (hi a)
  · funext a b c f g
    exact eq_of_heq (hc f g)

variable (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) (H : C ⥤ᵖ E)

/-- Composition of pseudofunctors is strictly associative.

The underlying prelax functors are equal by `rfl`; the two `mapId`/`mapComp`
fields differ by exactly one application of `H.map₂_comp`. -/
lemma comp_assoc : (F.comp G).comp H = F.comp (G.comp H) := by
  refine ext' rfl (fun a => heq_of_eq ?_) (fun f g => heq_of_eq ?_)
  · ext
    exact H.toPrelaxFunctor.map₂_comp_assoc _ _ _
  · ext
    exact H.toPrelaxFunctor.map₂_comp_assoc _ _ _

/-- Composition of pseudofunctors is strictly left unital.

This side has content: the identity pseudofunctor's `map₂` must be pushed
through with `F.map₂_id` before the unit law applies. -/
lemma id_comp' : (Pseudofunctor.id A).comp F = F := by
  refine ext' rfl (fun a => heq_of_eq ?_) (fun f g => heq_of_eq ?_)
  · ext
    exact Eq.trans (congrArg (· ≫ (F.mapId a).hom) (F.toPrelaxFunctor.map₂_id (𝟙 a)))
      (Category.id_comp _)
  · ext
    exact Eq.trans (congrArg (· ≫ (F.mapComp f g).hom) (F.toPrelaxFunctor.map₂_id (f ≫ g)))
      (Category.id_comp _)

/-- Composition of pseudofunctors is strictly right unital.

Easier than `id_comp'`: the identity pseudofunctor's compositors are
`Iso.refl`, so each goal is `Category.comp_id`. -/
lemma comp_id' : F.comp (Pseudofunctor.id B) = F := by
  refine ext' rfl (fun a => heq_of_eq ?_) (fun f g => heq_of_eq ?_)
  · ext
    exact Category.comp_id _
  · ext
    exact Category.comp_id _

end CategoryTheory.Pseudofunctor

namespace CategoryTheory.PrelaxFunctor

universe wA wD vA vD uA uD

variable {A : Type uA} [Bicategory.{wA, vA} A] {E : Type uD} [Bicategory.{wD, vD} E]

/-- Extensionality for prelax functors.

Once `obj` is only propositionally equal, the types of `map` and `map₂` differ,
so their equations must be stated with `HEq`. The two remaining fields are
propositions and are discarded by proof irrelevance. -/
lemma ext' {F₁ F₂ : PrelaxFunctor A E}
    (h_obj : F₁.obj = F₂.obj)
    (h_map : ∀ {a b : A} (f : a ⟶ b), HEq (F₁.map f) (F₂.map f))
    (h_map₂ : ∀ {a b : A} {f g : a ⟶ b} (η : f ⟶ g), HEq (F₁.map₂ η) (F₂.map₂ η)) :
    F₁ = F₂ := by
  cases F₁ with
  | mk toStruct₁ map₂_id₁ map₂_comp₁ =>
    cases F₂ with
    | mk toStruct₂ map₂_id₂ map₂_comp₂ =>
      cases toStruct₁ with
      | mk toPref₁ map₂₁ =>
        cases toStruct₂ with
        | mk toPref₂ map₂₂ =>
          have h_obj_pref : toPref₁.obj = toPref₂.obj := h_obj
          have h_pref : toPref₁ = toPref₂ := by
            cases toPref₁ with
            | mk obj₁ map₁ =>
              cases toPref₂ with
              | mk obj₂ map₂ =>
                have h_obj_eq : obj₁ = obj₂ := h_obj_pref
                cases h_obj_eq
                exact Prefunctor.ext (fun _ => rfl) (fun _ _ f => eq_of_heq (h_map f))
          cases h_pref
          have h_map₂_eq : @map₂₁ = @map₂₂ := by
            funext a b f g η
            exact eq_of_heq (h_map₂ η)
          cases h_map₂_eq
          rfl

end CategoryTheory.PrelaxFunctor
