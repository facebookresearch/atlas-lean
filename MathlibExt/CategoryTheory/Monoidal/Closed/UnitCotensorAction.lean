/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Copyright (c) 2026 Tsutomu Okano. All rights reserved.
Authors: Tsutomu Okano
-/

import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import MathlibExt.CategoryTheory.Monoidal.Closed.CoefficientShuffle

/-!
# Canonical unit internal-Hom action comparison

The existing unitNatIso is the original closed unit transpose. Its actual
inverse returns the full parameter arrow, and its complete cotensor action
retains the original unitors, evaluation and coefficient shuffle. No new
unit functor or supplied action-comparison dictionary is constructed.
-/

set_option autoImplicit false
noncomputable section
universe uI vI uV vV u v
open CategoryTheory MonoidalCategory
open scoped MonoidalClosed
namespace CategoryTheory.MonoidalClosed.UnitCotensorAction
variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [MonoidalClosed V]
/-- The canonical whole unit internal-Hom comparison is the original closed unit transpose. -/
theorem unitNatIso_hom (X : V) :
 (MonoidalClosed.unitNatIso (C := V)).hom.app X = MonoidalClosed.curry (λ_ X).hom := by
 apply MonoidalClosed.uncurry_injective
 rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_eq]
 have h := conjugateEquiv_counit (Adjunction.id (C := V)) (ihom.adjunction (𝟙_ V))
  (leftUnitorNatIso V).hom X
 change (tensorLeft (𝟙_ V)).map
   (((conjugateEquiv (Adjunction.id (C := V)) (ihom.adjunction (𝟙_ V))) (leftUnitorNatIso V).hom).app X) ≫
   (ihom.adjunction (𝟙_ V)).counit.app X = (λ_ X).hom
 change (tensorLeft (𝟙_ V)).map
   (((conjugateEquiv (Adjunction.id (C := V)) (ihom.adjunction (𝟙_ V))) (leftUnitorNatIso V).hom).app X) ≫
   (ihom.adjunction (𝟙_ V)).counit.app X = (λ_ X).hom ≫ 𝟙 X at h
 simpa only [Category.comp_id] using h
/-- Every actual unit-cotensor transpose returns the whole original parameter arrow. -/
theorem curry_post_unitIso {X Y : V} (f : (𝟙_ V) ⊗ X ⟶ Y) :
 MonoidalClosed.curry f ≫ (MonoidalClosed.unitNatIso (C := V)).inv.app Y = (λ_ X).inv ≫ f := by
 let g := (λ_ X).inv ≫ f
 have h : (MonoidalClosed.unitNatIso (C := V)).hom.app X ≫ (ihom (𝟙_ V)).map g = MonoidalClosed.curry f := by
  rw [unitNatIso_hom, ← MonoidalClosed.curry_natural_right]
  simp only [g, Iso.hom_inv_id_assoc]
 rw [← h, ← (MonoidalClosed.unitNatIso (C := V)).hom.naturality g]
 simp only [Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
 rfl
variable [BraidedCategory V]
/-- The original unit-cotensor action transports to the original parameter action through its full unitor. -/
theorem unitAction_post (A X Y : V) (g : A ⊗ X ⟶ Y) :
 MonoidalClosed.curry
  (CategoryTheory.MonoidalCategory.CoefficientShuffle.map (𝟙_ V) A ((ihom (𝟙_ V)).obj X) ≫
   (A ◁ (ihom.ev (𝟙_ V)).app X) ≫ g) ≫
   (MonoidalClosed.unitNatIso (C := V)).inv.app Y =
 (A ◁ (MonoidalClosed.unitNatIso (C := V)).inv.app X) ≫ g := by
 rw [curry_post_unitIso]
 have hUnit := curry_post_unitIso (V := V) ((ihom.ev (𝟙_ V)).app X)
 have he : MonoidalClosed.curry ((ihom.ev (𝟙_ V)).app X) = 𝟙 ((ihom (𝟙_ V)).obj X) := by
  exact (congrArg MonoidalClosed.curry (MonoidalClosed.uncurry_id_eq_ev (𝟙_ V) X).symm).trans
   (MonoidalClosed.curry_uncurry _)
 rw [he] at hUnit
 simp only [Category.id_comp] at hUnit
 change (MonoidalClosed.unitNatIso (C := V)).inv.app X =
  (λ_ ((ihom (𝟙_ V)).obj X)).inv ≫ (ihom.ev (𝟙_ V)).app X at hUnit
 rw [hUnit]
 dsimp only [CategoryTheory.MonoidalCategory.CoefficientShuffle.map]
 have h : (λ_ (A ⊗ ((ihom (𝟙_ V)).obj X))).inv ≫
   (α_ (𝟙_ V) A ((ihom (𝟙_ V)).obj X)).inv ≫
   ((β_ (𝟙_ V) A).hom ▷ ((ihom (𝟙_ V)).obj X)) ≫
   (α_ A (𝟙_ V) ((ihom (𝟙_ V)).obj X)).hom =
  A ◁ (λ_ ((ihom (𝟙_ V)).obj X)).inv := by
  rw [CategoryTheory.braiding_tensorUnit_left, comp_whiskerRight]
  monoidal
 rw [← Category.assoc, h]
 simp only [whiskerLeft_comp, Category.assoc]
end CategoryTheory.MonoidalClosed.UnitCotensorAction
