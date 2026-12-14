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

public import Mathlib.Order.WithBotTop
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Category.Preorder

/-!
# Extending an integer diagram by a zero bottom and a cocone top

Every finite index retains the original integer diagram. The bottom endpoint
is zero and the top endpoint is the actual object of the supplied cocone.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

universe u v

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C]

private def integerCoconeEIntObj (F : ℤ ⥤ C) (T : C) : EInt → C :=
  WithBotTop.rec 0 F.obj T

private def integerCoconeEIntMap (F : ℤ ⥤ C) (T : C)
    (ι : ∀ i, F.obj i ⟶ T) {i j : EInt} (f : i ⟶ j) :
    integerCoconeEIntObj F T i ⟶ integerCoconeEIntObj F T j := by
  induction i using WithBotTop.rec with
  | bot =>
      induction j using WithBotTop.rec with
      | bot => exact 𝟙 _
      | coe j => exact 0
      | top => exact 0
  | coe i =>
      induction j using WithBotTop.rec with
      | bot => exact 0
      | coe j => exact F.map (homOfLE (by simpa using leOfHom f))
      | top => exact ι i
  | top =>
      induction j using WithBotTop.rec with
      | bot => exact 0
      | coe j => exact 0
      | top => exact 𝟙 _

/-- Extend the entire integer diagram, with its actual cocone maps at `⊤`
and the zero object at `⊥`. No finite index is omitted or zeroed. -/
def integerCoconeEIntExtension (F : ℤ ⥤ C) (T : C)
    (ι : ∀ i, F.obj i ⟶ T)
    (hι : ∀ {i j : ℤ} (f : i ⟶ j), F.map f ≫ ι j = ι i) : EInt ⥤ C where
  obj := WithBotTop.rec 0 F.obj T
  map {i j} f := by
    induction i using WithBotTop.rec with
    | bot =>
        induction j using WithBotTop.rec with
        | bot => exact 𝟙 _
        | coe j => exact 0
        | top => exact 0
    | coe i =>
        induction j using WithBotTop.rec with
        | bot => exact 0
        | coe j => exact F.map (homOfLE (by simpa using leOfHom f))
        | top => exact ι i
    | top =>
        induction j using WithBotTop.rec with
        | bot => exact 0
        | coe j => exact 0
        | top => exact 𝟙 _
  map_id i := by
    change integerCoconeEIntMap F T ι (𝟙 i) = 𝟙 (integerCoconeEIntObj F T i)
    induction i using WithBotTop.rec
    all_goals dsimp only [integerCoconeEIntMap, integerCoconeEIntObj]
    all_goals simp only [Functor.map_id]
  map_comp {i j k} f g := by
    change integerCoconeEIntMap F T ι (f ≫ g) =
      integerCoconeEIntMap F T ι f ≫ integerCoconeEIntMap F T ι g
    have hf := leOfHom f
    have hg := leOfHom g
    induction i using WithBotTop.rec <;> induction j using WithBotTop.rec <;>
      induction k using WithBotTop.rec
    all_goals try simp at hf hg
    all_goals dsimp only [integerCoconeEIntMap, integerCoconeEIntObj]
    all_goals simp only [Functor.map_comp, hι, zero_comp, comp_zero,
      Category.id_comp, Category.comp_id]

@[simp]
theorem integerCoconeEIntExtension_obj_bot (F : ℤ ⥤ C) (T : C)
    (ι : ∀ i, F.obj i ⟶ T) (hι : ∀ {i j : ℤ} (f : i ⟶ j), F.map f ≫ ι j = ι i) :
    (integerCoconeEIntExtension F T ι hι).obj ⊥ = 0 := rfl

@[simp]
theorem integerCoconeEIntExtension_obj_coe (F : ℤ ⥤ C) (T : C)
    (ι : ∀ i, F.obj i ⟶ T) (hι : ∀ {i j : ℤ} (f : i ⟶ j), F.map f ≫ ι j = ι i)
    (i : ℤ) : (integerCoconeEIntExtension F T ι hι).obj (i : EInt) = F.obj i := rfl

@[simp]
theorem integerCoconeEIntExtension_obj_top (F : ℤ ⥤ C) (T : C)
    (ι : ∀ i, F.obj i ⟶ T) (hι : ∀ {i j : ℤ} (f : i ⟶ j), F.map f ≫ ι j = ι i) :
    (integerCoconeEIntExtension F T ι hι).obj ⊤ = T := rfl

@[simp]
theorem integerCoconeEIntExtension_map_coe (F : ℤ ⥤ C) (T : C)
    (ι : ∀ i, F.obj i ⟶ T) (hι : ∀ {i j : ℤ} (f : i ⟶ j), F.map f ≫ ι j = ι i)
    (i j : ℤ) (h : i ≤ j) :
    (integerCoconeEIntExtension F T ι hι).map
        (homOfLE (show (i : EInt) ≤ (j : EInt) by simpa using h)) =
      F.map (homOfLE h) := rfl

@[simp]
theorem integerCoconeEIntExtension_map_toTop (F : ℤ ⥤ C) (T : C)
    (ι : ∀ i, F.obj i ⟶ T) (hι : ∀ {i j : ℤ} (f : i ⟶ j), F.map f ≫ ι j = ι i)
    (i : ℤ) :
    (integerCoconeEIntExtension F T ι hι).map
        (homOfLE (show (i : EInt) ≤ ⊤ from le_top)) = ι i := rfl

variable [Abelian C]

/-- Monic finite maps and monic actual cocone maps give a monic extended
integer diagram, including the zero endpoint. -/
theorem integerCoconeEIntExtension_map_mono (F : ℤ ⥤ C) (T : C)
    (ι : ∀ i, F.obj i ⟶ T) (hι : ∀ {i j : ℤ} (f : i ⟶ j), F.map f ≫ ι j = ι i)
    (hF : ∀ {i j : ℤ} (f : i ⟶ j), Mono (F.map f)) (hT : ∀ i, Mono (ι i))
    {i j : EInt} (f : i ⟶ j) : Mono ((integerCoconeEIntExtension F T ι hι).map f) := by
  have hf := leOfHom f
  induction i using WithBotTop.rec <;> induction j using WithBotTop.rec
  all_goals try simp at hf
  all_goals dsimp only [integerCoconeEIntExtension, integerCoconeEIntMap, integerCoconeEIntObj]
  all_goals first | exact hF _ | exact hT _ | infer_instance

end CategoryTheory.Functor
