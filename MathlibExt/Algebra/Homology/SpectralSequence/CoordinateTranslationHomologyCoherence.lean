/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralSequence.CoordinateTranslationPageCoherence
import Mathlib.Tactic

/-! # The native homology charts respect identity and ordered translation -/

@[expose] public section
noncomputable section
set_option autoImplicit false

universe u v

namespace CategoryTheory.SpectralSequence

open Category Limits

variable {C : Type u} [Category.{v} C] [Abelian C] {v₀ : ℤ × ℤ}

@[reassoc]
theorem coordinateTranslatePageZeroIso_component
    (K : HomologicalComplex C (ComplexShape.up' v₀)) (p : ℤ × ℤ) :
    (coordinateTranslatePageZeroIso K).hom.f p =
      (coordinateTranslatePageAtIso K 0 p).hom ≫
        eqToHom (by rw [sub_zero]) := by
  dsimp [coordinateTranslatePageZeroIso, coordinateTranslatePageAtIso,
    HomologicalComplex.restrictionXIso, HomologicalComplex.Hom.isoOfComponents]
  simp

@[reassoc]
theorem coordinateTranslatePageAddIso_component
    (K : HomologicalComplex C (ComplexShape.up' v₀)) (s t p : ℤ × ℤ) :
    (coordinateTranslatePageAddIso K s t).hom.f p ≫
        (coordinateTranslatePageAtIso K (s + t) p).hom =
      (coordinateTranslatePageAtIso (coordinateTranslatePage K s) t p).hom ≫
        (coordinateTranslatePageAtIso K s (p - t)).hom ≫
          eqToHom (by congr 1; abel) := by
  dsimp [coordinateTranslatePageAddIso, coordinateTranslatePageAtIso,
    HomologicalComplex.restrictionXIso, HomologicalComplex.Hom.isoOfComponents]
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]

/-- Native cycle readout of zero translation agrees with the original cycle-map chart. -/
theorem coordinateTranslateCyclesIso_zero
    (K : HomologicalComplex C (ComplexShape.up' v₀)) (p : ℤ × ℤ) :
    HomologicalComplex.cyclesMap (coordinateTranslatePageZeroIso K).hom p =
      (coordinateTranslateCyclesIso K 0 p).hom ≫ eqToHom (by rw [sub_zero]) := by
  apply (cancel_mono (K.iCycles p)).1
  rw [HomologicalComplex.cyclesMap_i, coordinateTranslatePageZeroIso_component]
  simp only [sub_zero, eqToHom_refl, Category.comp_id,
    coordinateTranslateCyclesIso_hom_iCycles, Category.assoc]

/-- Native homology readout of zero translation agrees with the original homology-map chart. -/
theorem coordinateTranslateHomologyIso_zero
    (K : HomologicalComplex C (ComplexShape.up' v₀)) (p : ℤ × ℤ) :
    HomologicalComplex.homologyMap (coordinateTranslatePageZeroIso K).hom p =
      (coordinateTranslateHomologyIso K 0 p).hom ≫ eqToHom (by rw [sub_zero]) := by
  apply (cancel_epi ((coordinateTranslatePage K 0).homologyπ p)).1
  rw [HomologicalComplex.homologyπ_naturality, coordinateTranslateCyclesIso_zero]
  simp only [sub_zero, eqToHom_refl, Category.comp_id, ← Category.assoc,
    coordinateTranslateHomologyIso_homologyπ]

/-- Ordered translation has the same cycle chart as the sum displacement. -/
theorem coordinateTranslateCyclesIso_add
    (K : HomologicalComplex C (ComplexShape.up' v₀)) (s t p : ℤ × ℤ) :
    HomologicalComplex.cyclesMap (coordinateTranslatePageAddIso K s t).hom p ≫
        (coordinateTranslateCyclesIso K (s + t) p).hom =
      (coordinateTranslateCyclesIso (coordinateTranslatePage K s) t p).hom ≫
        (coordinateTranslateCyclesIso K s (p - t)).hom ≫
          eqToHom (by congr 1; abel) := by
  apply (cancel_mono (K.iCycles (p - (s + t)))).1
  have hp : (p - t) - s = p - (s + t) := by abel
  simp only [Category.assoc, coordinateTranslateCyclesIso_hom_iCycles,
    HomologicalComplex.cyclesMap_i_assoc, coordinateTranslatePageAddIso_component]
  rw [← hp]
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Category.assoc,
    coordinateTranslateCyclesIso_hom_iCycles_assoc]

/-- Native homology readout composes through the actual sum-translation page isomorphism. -/
theorem coordinateTranslateHomologyIso_add
    (K : HomologicalComplex C (ComplexShape.up' v₀)) (s t p : ℤ × ℤ) :
    HomologicalComplex.homologyMap (coordinateTranslatePageAddIso K s t).hom p ≫
        (coordinateTranslateHomologyIso K (s + t) p).hom =
      (coordinateTranslateHomologyIso (coordinateTranslatePage K s) t p).hom ≫
        (coordinateTranslateHomologyIso K s (p - t)).hom ≫
          eqToHom (by congr 1; abel) := by
  apply (cancel_epi
    ((coordinateTranslatePage (coordinateTranslatePage K s) t).homologyπ p)).1
  have hp : (p - t) - s = p - (s + t) := by abel
  calc
    (coordinateTranslatePage (coordinateTranslatePage K s) t).homologyπ p ≫
        (HomologicalComplex.homologyMap (coordinateTranslatePageAddIso K s t).hom p ≫
          (coordinateTranslateHomologyIso K (s + t) p).hom) =
        HomologicalComplex.cyclesMap (coordinateTranslatePageAddIso K s t).hom p ≫
          (coordinateTranslateCyclesIso K (s + t) p).hom ≫
            K.homologyπ (p - (s + t)) := by
      rw [← Category.assoc, HomologicalComplex.homologyπ_naturality,
        Category.assoc, coordinateTranslateHomologyIso_homologyπ]
    _ = (coordinateTranslateCyclesIso (coordinateTranslatePage K s) t p).hom ≫
        (coordinateTranslateCyclesIso K s (p - t)).hom ≫
          eqToHom (by congr 1; abel) ≫ K.homologyπ (p - (s + t)) := by
      rw [← Category.assoc, coordinateTranslateCyclesIso_add]
      simp only [Category.assoc]
    _ = (coordinateTranslatePage (coordinateTranslatePage K s) t).homologyπ p ≫
        ((coordinateTranslateHomologyIso (coordinateTranslatePage K s) t p).hom ≫
          (coordinateTranslateHomologyIso K s (p - t)).hom ≫
            eqToHom (by congr 1; abel)) := by
      simp only [hp, eqToHom_refl, Category.id_comp, Category.comp_id,
        ← Category.assoc, coordinateTranslateHomologyIso_homologyπ]

end CategoryTheory.SpectralSequence
