/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-!
# Actual Yoneda class readers in both variables

The positive native class of a short exact complex, followed by a
degree-zero morphism, is its pushout class. Pullback in the presentation
and postcomposition in the coefficient preserve this same class.
An exact additive functor transports the actual short exact complex and
its positive connecting class. These statements use independent Ext and
category universes and require no projectivity of the coefficient.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

namespace CategoryTheory.ShortComplex.ShortExact

universe uC vC uD vD w w'

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{w} C]
  {S T : ShortComplex C} (hS : S.ShortExact) (hT : T.ShortExact)

/-- A coefficient map postcomposes the original positive pushout class. -/
theorem extClass_comp_mk₀_postcomp {Y Y' : C} (k : S.X₁ ⟶ Y) (g : Y ⟶ Y') :
    (hS.extClass.comp (Ext.mk₀ k) (add_zero 1)).comp (Ext.mk₀ g) (add_zero 1) =
      hS.extClass.comp (Ext.mk₀ (k ≫ g)) (add_zero 1) := by
  simpa only [Ext.mk₀_comp_mk₀] using
    Ext.comp_assoc hS.extClass (Ext.mk₀ k) (Ext.mk₀ g) rfl rfl rfl

/-- Pullback of a presentation uses its first component on the connecting representative. -/
theorem extClass_comp_mk₀_naturality (φ : T ⟶ S) {Y : C} (k : S.X₁ ⟶ Y) :
    (Ext.mk₀ φ.τ₃).comp (hS.extClass.comp (Ext.mk₀ k) (add_zero 1)) (zero_add 1) =
      hT.extClass.comp (Ext.mk₀ (φ.τ₁ ≫ k)) (add_zero 1) := by
  calc
    _ = ((Ext.mk₀ φ.τ₃).comp hS.extClass (zero_add 1)).comp
        (Ext.mk₀ k) (add_zero 1) :=
      (Ext.comp_assoc (Ext.mk₀ φ.τ₃) hS.extClass (Ext.mk₀ k) rfl rfl rfl).symm
    _ = (hT.extClass.comp (Ext.mk₀ φ.τ₁) (add_zero 1)).comp
        (Ext.mk₀ k) (add_zero 1) := by rw [← hT.extClass_naturality hS φ]
    _ = _ := by
      simpa only [Ext.mk₀_comp_mk₀] using
        Ext.comp_assoc hT.extClass (Ext.mk₀ φ.τ₁) (Ext.mk₀ k) rfl rfl rfl

/-- The actual pullback and coefficient routes retain the same original representative. -/
theorem extClass_comp_mk₀_both (φ : T ⟶ S) {Y Y' : C}
    (k : S.X₁ ⟶ Y) (g : Y ⟶ Y') :
    ((Ext.mk₀ φ.τ₃).comp (hS.extClass.comp (Ext.mk₀ k) (add_zero 1))
        (zero_add 1)).comp (Ext.mk₀ g) (add_zero 1) =
      hT.extClass.comp (Ext.mk₀ (φ.τ₁ ≫ k ≫ g)) (add_zero 1) := by
  rw [extClass_comp_mk₀_naturality hS hT φ k,
    extClass_comp_mk₀_postcomp hT (φ.τ₁ ≫ k) g]
  simp only [Category.assoc]

variable {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{w'} D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- An exact functor maps the actual connecting class and its original coefficient map. -/
theorem extClass_comp_mk₀_mapExactFunctor {Y : C} (k : S.X₁ ⟶ Y) :
    (hS.extClass.comp (Ext.mk₀ k) (add_zero 1)).mapExactFunctor F =
      (hS.map_of_exact F).extClass.comp (Ext.mk₀ (F.map k)) (add_zero 1) := by
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass, Ext.mapExactFunctor_mk₀]

/-- The mapped connecting representative also retains a subsequent coefficient map. -/
theorem extClass_comp_mk₀_mapExactFunctor_postcomp {Y : C} {Y' : D}
    (k : S.X₁ ⟶ Y) (g : F.obj Y ⟶ Y') :
    ((hS.extClass.comp (Ext.mk₀ k) (add_zero 1)).mapExactFunctor F).comp
        (Ext.mk₀ g) (add_zero 1) =
      (hS.map_of_exact F).extClass.comp (Ext.mk₀ (F.map k ≫ g)) (add_zero 1) := by
  rw [extClass_comp_mk₀_mapExactFunctor, extClass_comp_mk₀_postcomp]

end CategoryTheory.ShortComplex.ShortExact
