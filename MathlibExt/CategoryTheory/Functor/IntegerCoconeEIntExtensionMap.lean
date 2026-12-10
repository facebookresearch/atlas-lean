/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Functor.IntegerCoconeEIntExtension

/-!
# Maps of the original integer cocone extension

A natural transformation of integer diagrams and a map of their actual
cocone points extend to the same diagrams indexed by extended integers.
The bottom component is the identity on zero, the finite components are the
original transformation, and the top component is the original cocone map.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

universe u v

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C]
  {F G H : ℤ ⥤ C} {T U V : C}

/-- Extend an actual cocone-map square without replacing either cocone point. -/
def integerCoconeEIntExtensionMap
    (ιF : ∀ i, F.obj i ⟶ T)
    (hF : ∀ {i j : ℤ} (f : i ⟶ j), F.map f ≫ ιF j = ιF i)
    (ιG : ∀ i, G.obj i ⟶ U)
    (hG : ∀ {i j : ℤ} (f : i ⟶ j), G.map f ≫ ιG j = ιG i)
    (φ : F ⟶ G) (τ : T ⟶ U)
    (w : ∀ i, ιF i ≫ τ = φ.app i ≫ ιG i) :
    integerCoconeEIntExtension F T ιF hF ⟶
      integerCoconeEIntExtension G U ιG hG where
  app i := by
    induction i using WithBotTop.rec with
    | bot => exact 𝟙 (0 : C)
    | coe i => exact φ.app i
    | top => exact τ
  naturality i j f := by
    have hf := leOfHom f
    induction i using WithBotTop.rec <;> induction j using WithBotTop.rec
    all_goals try simp at hf
    all_goals dsimp only [integerCoconeEIntExtension]
    all_goals first | exact φ.naturality _ | exact w _ |
      simp only [Category.id_comp, Category.comp_id, zero_comp, comp_zero]

@[simp]
theorem integerCoconeEIntExtensionMap_app_bot
    (ιF : ∀ i, F.obj i ⟶ T)
    (hF : ∀ {i j : ℤ} (f : i ⟶ j), F.map f ≫ ιF j = ιF i)
    (ιG : ∀ i, G.obj i ⟶ U)
    (hG : ∀ {i j : ℤ} (f : i ⟶ j), G.map f ≫ ιG j = ιG i)
    (φ : F ⟶ G) (τ : T ⟶ U) (w : ∀ i, ιF i ≫ τ = φ.app i ≫ ιG i) :
    (integerCoconeEIntExtensionMap ιF hF ιG hG φ τ w).app ⊥ = 𝟙 (0 : C) := rfl

@[simp]
theorem integerCoconeEIntExtensionMap_app_coe
    (ιF : ∀ i, F.obj i ⟶ T)
    (hF : ∀ {i j : ℤ} (f : i ⟶ j), F.map f ≫ ιF j = ιF i)
    (ιG : ∀ i, G.obj i ⟶ U)
    (hG : ∀ {i j : ℤ} (f : i ⟶ j), G.map f ≫ ιG j = ιG i)
    (φ : F ⟶ G) (τ : T ⟶ U) (w : ∀ i, ιF i ≫ τ = φ.app i ≫ ιG i)
    (i : ℤ) :
    (integerCoconeEIntExtensionMap ιF hF ιG hG φ τ w).app (i : EInt) = φ.app i := rfl

@[simp]
theorem integerCoconeEIntExtensionMap_app_top
    (ιF : ∀ i, F.obj i ⟶ T)
    (hF : ∀ {i j : ℤ} (f : i ⟶ j), F.map f ≫ ιF j = ιF i)
    (ιG : ∀ i, G.obj i ⟶ U)
    (hG : ∀ {i j : ℤ} (f : i ⟶ j), G.map f ≫ ιG j = ιG i)
    (φ : F ⟶ G) (τ : T ⟶ U) (w : ∀ i, ιF i ≫ τ = φ.app i ≫ ιG i) :
    (integerCoconeEIntExtensionMap ιF hF ιG hG φ τ w).app ⊤ = τ := rfl

end CategoryTheory.Functor
