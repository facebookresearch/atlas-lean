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

public import Mathlib.CategoryTheory.Bicategory.Strict.Basic
public import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor

import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
Gurski, *An Algebraic Theory of Tricategories*, Chapter 5 — infrastructure.

# Strict 2-functors with a prescribed action on objects

Gurski's Chapter 5 works entirely with **strict 2-categories** (`Bicategory` + `Bicategory.Strict`)
and **strict 2-functors**.  Mathlib v4.31 has `StrictPseudofunctor`, but for the Gray tensor product
we need something it cannot give: several strict 2-functors that **agree on objects on the nose**.

Concretely, Gurski's Proposition 5.2.2 asks for a strict 2-functor `F_{a}` for every object `a` of
`A₁` and a strict 2-functor `F_{b}` for every object `b` of `A₂`, *subject to*
`F_{a}(b) = F_{b}(a)`.  If that is a propositional equality between the `obj` fields of two
`StrictPseudofunctor`s then every subsequent 2-cell has to be transported along it, and the
interchanger `γ` becomes unstateable without `eqToHom` on both sides.

The fix is to make the object map a **parameter**:

    StrictFunctor A C obj

is a strict 2-functor `A ⥤ C` whose action on objects is *definitionally* `obj`.  Two such functors
with the same `obj` then have literally the same source and target 1-cells, and `γ` types check
with no transport at all.

This is the only new idea in this file; everything else is the usual 2-functor bookkeeping.

## Main definitions

* `CategoryTheory.Gray.StrictFunctor` — a strict 2-functor with prescribed action on objects.
* `CategoryTheory.Gray.StrictFunctor.id`, `.comp` — identity and composition.
* `CategoryTheory.Gray.StrictFunctor.toStrictPseudofunctor` — the bridge to Mathlib.

## References

* Gurski, *An Algebraic Theory of Tricategories*, §5.2.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace CategoryTheory.Gray

open Bicategory

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

variable (A : Type u₁) [Bicategory.{w₁, v₁} A] [Bicategory.Strict A]
variable (B : Type u₂) [Bicategory.{w₂, v₂} B] [Bicategory.Strict B]
variable (C : Type u₃) [Bicategory.{w₃, v₃} C] [Bicategory.Strict C]

/-- A **strict 2-functor** `A ⥤ C` between strict 2-categories whose action on objects is fixed to
be the given function `obj`.

Everything is preserved on the nose: identities, composition of 1-cells, identity and vertical
composition of 2-cells.  The two whiskering laws carry `eqToHom`s because `map (f ≫ g)` and
`map f ≫ map g` are *equal but not syntactically equal* 1-cells, so the 2-cells between them live
in types indexed by different terms.  This is the same device Mathlib uses in
`StrictPseudofunctorPreCore`. -/
structure StrictFunctor (obj : A → C) where
  /-- Action on 1-cells. -/
  map {a a' : A} (f : a ⟶ a') : obj a ⟶ obj a'
  /-- Action on 2-cells. -/
  map₂ {a a' : A} {f g : a ⟶ a'} (η : f ⟶ g) : map f ⟶ map g
  /-- Identity 1-cells are preserved strictly. -/
  map_id (a : A) : map (𝟙 a) = 𝟙 (obj a) := by cat_disch
  /-- Composition of 1-cells is preserved strictly. -/
  map_comp {a b c : A} (f : a ⟶ b) (g : b ⟶ c) : map (f ≫ g) = map f ≫ map g := by cat_disch
  /-- Identity 2-cells are preserved. -/
  map₂_id {a a' : A} (f : a ⟶ a') : map₂ (𝟙 f) = 𝟙 (map f) := by cat_disch
  /-- Vertical composition of 2-cells is preserved. -/
  map₂_comp {a a' : A} {f g h : a ⟶ a'} (η : f ⟶ g) (θ : g ⟶ h) :
      map₂ (η ≫ θ) = map₂ η ≫ map₂ θ := by cat_disch
  /-- Left whiskering is preserved. -/
  map₂_whiskerLeft {a b c : A} (f : a ⟶ b) {g g' : b ⟶ c} (β : g ⟶ g') :
      map₂ (f ◁ β) = eqToHom (map_comp f g) ≫ (map f ◁ map₂ β) ≫ eqToHom (map_comp f g').symm
  /-- Right whiskering is preserved. -/
  map₂_whiskerRight {a b c : A} {f f' : a ⟶ b} (α : f ⟶ f') (g : b ⟶ c) :
      map₂ (α ▷ g) = eqToHom (map_comp f g) ≫ (map₂ α ▷ map g) ≫ eqToHom (map_comp f' g).symm

namespace StrictFunctor

attribute [reassoc (attr := simp)] map₂_id map₂_comp
attribute [simp] map_id map_comp

variable {A B C}

/-- Extensionality for strict 2-functors with a prescribed object map.

The `map` fields have the same type because `obj` is a shared parameter, so pointwise equality is
enough there.  The type of `map₂` depends on `map`, hence its pointwise comparison is heterogeneous
until the `map` fields have been identified.  All remaining fields are propositions and are
discarded by proof irrelevance. -/
@[ext]
theorem ext {obj : A → C} {F G : StrictFunctor A C obj}
    (hMap : ∀ {a a' : A} (f : a ⟶ a'), F.map f = G.map f)
    (hMap₂ : ∀ {a a' : A} {f g : a ⟶ a'} (η : f ⟶ g), HEq (F.map₂ η) (G.map₂ η)) :
    F = G := by
  obtain ⟨mapF, map₂F, mapIdF, mapCompF, map₂IdF, map₂CompF, map₂WhiskerLeftF,
    map₂WhiskerRightF⟩ := F
  obtain ⟨mapG, map₂G, mapIdG, mapCompG, map₂IdG, map₂CompG, map₂WhiskerLeftG,
    map₂WhiskerRightG⟩ := G
  dsimp only at hMap hMap₂
  have hMapEq : @mapF = @mapG :=
    funext (fun a => funext (fun a' => funext (fun f => hMap f)))
  subst hMapEq
  have hMap₂Eq : @map₂F = @map₂G :=
    funext (fun a =>
      funext (fun a' =>
        funext (fun f => funext (fun g => funext (fun η => eq_of_heq (hMap₂ η))))))
  subst hMap₂Eq
  rfl

/-- A strict 2-functor commutes with `eqToHom`. -/
@[simp]
lemma map₂_eqToHom {obj : A → C} (F : StrictFunctor A C obj) {a a' : A} {f g : a ⟶ a'}
    (h : f = g) : F.map₂ (eqToHom h) = eqToHom (congrArg F.map h) := by
  subst h; simp

/-- A strict 2-functor sends isomorphism 2-cells to isomorphism 2-cells. -/
@[simps]
def map₂Iso {obj : A → C} (F : StrictFunctor A C obj) {a a' : A} {f g : a ⟶ a'} (η : f ≅ g) :
    F.map f ≅ F.map g where
  hom := F.map₂ η.hom
  inv := F.map₂ η.inv
  hom_inv_id := by rw [← F.map₂_comp, η.hom_inv_id, F.map₂_id]
  inv_hom_id := by rw [← F.map₂_comp, η.inv_hom_id, F.map₂_id]

/-- The identity strict 2-functor. -/
@[simps]
def id : StrictFunctor A A (fun a => a) where
  map f := f
  map₂ η := η
  map₂_whiskerLeft := by intros; simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  map₂_whiskerRight := by intros; simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Composition of strict 2-functors. -/
@[simps]
def comp {objF : A → B} {objG : B → C} (F : StrictFunctor A B objF) (G : StrictFunctor B C objG) :
    StrictFunctor A C (fun a => objG (objF a)) where
  map f := G.map (F.map f)
  map₂ η := G.map₂ (F.map₂ η)
  map_id a := by rw [F.map_id, G.map_id]
  map_comp f g := by rw [F.map_comp, G.map_comp]
  map₂_id f := by rw [F.map₂_id, G.map₂_id]
  map₂_comp η θ := by rw [F.map₂_comp, G.map₂_comp]
  map₂_whiskerLeft := by
    intro a b c f g g' β
    rw [F.map₂_whiskerLeft, G.map₂_comp, G.map₂_comp, G.map₂_whiskerLeft]
    simp
  map₂_whiskerRight := by
    intro a b c f f' α g
    rw [F.map₂_whiskerRight, G.map₂_comp, G.map₂_comp, G.map₂_whiskerRight]
    simp

/-- The underlying `Mathlib` strict pseudofunctor of a `StrictFunctor`.  This is the bridge that
lets Gray-tensor material be consumed by Mathlib's bicategory API. -/
def toStrictPseudofunctor {obj : A → C} (F : StrictFunctor A C obj) : StrictPseudofunctor A C :=
  StrictPseudofunctor.mk'
    { obj := obj
      map := F.map
      map₂ := F.map₂
      map_id := F.map_id
      map_comp := F.map_comp
      map₂_id := F.map₂_id
      map₂_comp := F.map₂_comp
      map₂_whisker_left := fun f _ _ β => F.map₂_whiskerLeft f β
      map₂_whisker_right := fun α g => F.map₂_whiskerRight α g
      map₂_left_unitor := by
        intro a b f
        rw [Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.leftUnitor_eqToIso]
        simp
      map₂_right_unitor := by
        intro a b f
        rw [Bicategory.Strict.rightUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso]
        simp
      map₂_associator := by
        intro a b c d f g h
        rw [Bicategory.Strict.associator_eqToIso, Bicategory.Strict.associator_eqToIso]
        simp }

@[simp]
lemma toStrictPseudofunctor_obj {obj : A → C} (F : StrictFunctor A C obj) (a : A) :
    F.toStrictPseudofunctor.obj a = obj a := rfl

@[simp]
lemma toStrictPseudofunctor_map {obj : A → C} (F : StrictFunctor A C obj) {a a' : A}
    (f : a ⟶ a') : F.toStrictPseudofunctor.map f = F.map f := rfl

@[simp]
lemma toStrictPseudofunctor_map₂ {obj : A → C} (F : StrictFunctor A C obj) {a a' : A}
    {f g : a ⟶ a'} (η : f ⟶ g) : F.toStrictPseudofunctor.map₂ η = F.map₂ η := rfl

end StrictFunctor

end CategoryTheory.Gray
