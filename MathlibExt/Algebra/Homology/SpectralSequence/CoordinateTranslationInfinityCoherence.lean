/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralSequence.CoordinateTranslationInfinity
public import MathlibExt.Algebra.Homology.SpectralSequence.CoordinateTranslationAction
import Mathlib.Tactic

/-! # Inverse and ordered-composition laws for genuine infinity coordinate readout -/

@[expose] public section
noncomputable section
set_option autoImplicit false

universe u v

namespace CategoryTheory.SpectralSequence

open Category Limits

variable {C : Type u} [Category.{v} C] [Abelian C]
  [LocallySmall.{v} C] [WellPowered.{v} C]
  [HasWidePullbacks.{v} C] [HasCoproducts.{v} C]
  {w : ℤ → ℤ × ℤ} {r₀ : ℤ}

/-- Zero coordinate displacement gives the same genuine cycle map as the native unit chart. -/
theorem coordinateTranslateInfinityCyclesIso_zero
    (E : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀) (p : ℤ × ℤ) :
    nativeInfinityCyclesMap (coordinateTranslateZeroIso E).hom p =
      (coordinateTranslateInfinityCyclesIso E 0 p).hom ≫ eqToHom (by rw [sub_zero]) := by
  apply (cancel_mono (nativeInfinityCycles E p).arrow).1
  rw [nativeInfinityCyclesMap_arrow]
  rw [coordinateTranslatePageZeroIso_component]
  simp only [sub_zero, eqToHom_refl, Category.comp_id, Category.assoc,
    coordinateTranslateInfinityCyclesIso_arrow]

/-- Zero coordinate displacement gives the same genuine infinity map as the native unit chart. -/
theorem coordinateTranslateInfinityIso_zero
    (E : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀) (p : ℤ × ℤ) :
    nativeInfinityMap (coordinateTranslateZeroIso E).hom p =
      (coordinateTranslateInfinityIso E 0 p).hom ≫ eqToHom (by rw [sub_zero]) := by
  apply (cancel_epi (nativeInfinityPageProjection (coordinateTranslate E 0) p)).1
  rw [nativeInfinityPageProjection_map, coordinateTranslateInfinityCyclesIso_zero]
  simp only [sub_zero, eqToHom_refl, Category.comp_id, ← Category.assoc,
    coordinateTranslateInfinityIso_projection]

@[reassoc (attr := simp)]
theorem coordinateTranslateInfinityIso_inv_projection
    (E : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀) (t p : ℤ × ℤ) :
    nativeInfinityPageProjection E (p - t) ≫ (coordinateTranslateInfinityIso E t p).inv =
      (coordinateTranslateInfinityCyclesIso E t p).inv ≫
        nativeInfinityPageProjection (coordinateTranslate E t) p := by
  apply (cancel_mono (coordinateTranslateInfinityIso E t p).hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
    coordinateTranslateInfinityIso_projection, Iso.inv_hom_id_assoc]

@[reassoc]
theorem coordinateTranslateInfinityIso_inverse_naturality
    {E F : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀}
    (f : E ⟶ F) (t p : ℤ × ℤ) :
    nativeInfinityMap f (p - t) ≫ (coordinateTranslateInfinityIso F t p).inv =
      (coordinateTranslateInfinityIso E t p).inv ≫
        nativeInfinityMap (coordinateTranslateMap f t) p := by
  apply (cancel_epi (coordinateTranslateInfinityIso E t p).hom).1
  rw [← Category.assoc, ← coordinateTranslateInfinityIso_naturality,
    Category.assoc, Iso.hom_inv_id, Category.comp_id,
    ← Category.assoc, Iso.hom_inv_id, Category.id_comp]

/-- Ordered native coordinate readouts agree with the actual sum-translation cycle chart. -/
theorem coordinateTranslateInfinityCyclesIso_add
    (E : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀) (s t p : ℤ × ℤ) :
    nativeInfinityCyclesMap (coordinateTranslateAddIso E s t).hom p ≫
        (coordinateTranslateInfinityCyclesIso E (s + t) p).hom =
      (coordinateTranslateInfinityCyclesIso (coordinateTranslate E s) t p).hom ≫
        (coordinateTranslateInfinityCyclesIso E s (p - t)).hom ≫
          eqToHom (by congr 1; abel) := by
  apply (cancel_mono (nativeInfinityCycles E (p - (s + t))).arrow).1
  have hp : (p - t) - s = p - (s + t) := by abel
  simp only [Category.assoc, coordinateTranslateInfinityCyclesIso_arrow,
    nativeInfinityCyclesMap_arrow_assoc]
  rw [coordinateTranslatePageAddIso_component]
  rw [← hp]
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Category.assoc,
    coordinateTranslateInfinityCyclesIso_arrow_assoc]

/-- The genuine infinity sum-translation comparison is the composite of the two native readouts. -/
theorem coordinateTranslateInfinityIso_add
    (E : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀) (s t p : ℤ × ℤ) :
    nativeInfinityMap (coordinateTranslateAddIso E s t).hom p ≫
        (coordinateTranslateInfinityIso E (s + t) p).hom =
      (coordinateTranslateInfinityIso (coordinateTranslate E s) t p).hom ≫
        (coordinateTranslateInfinityIso E s (p - t)).hom ≫
          eqToHom (by congr 1; abel) := by
  apply (cancel_epi
    (nativeInfinityPageProjection (coordinateTranslate (coordinateTranslate E s) t) p)).1
  have hp : (p - t) - s = p - (s + t) := by abel
  calc
    nativeInfinityPageProjection (coordinateTranslate (coordinateTranslate E s) t) p ≫
        (nativeInfinityMap (coordinateTranslateAddIso E s t).hom p ≫
          (coordinateTranslateInfinityIso E (s + t) p).hom) =
        nativeInfinityCyclesMap (coordinateTranslateAddIso E s t).hom p ≫
          (coordinateTranslateInfinityCyclesIso E (s + t) p).hom ≫
            nativeInfinityPageProjection E (p - (s + t)) := by
      rw [← Category.assoc, nativeInfinityPageProjection_map, Category.assoc,
        coordinateTranslateInfinityIso_projection]
    _ = (coordinateTranslateInfinityCyclesIso (coordinateTranslate E s) t p).hom ≫
        (coordinateTranslateInfinityCyclesIso E s (p - t)).hom ≫
          eqToHom (by congr 1; abel) ≫ nativeInfinityPageProjection E (p - (s + t)) := by
      rw [← Category.assoc, coordinateTranslateInfinityCyclesIso_add]
      simp only [Category.assoc]
    _ = nativeInfinityPageProjection (coordinateTranslate (coordinateTranslate E s) t) p ≫
        ((coordinateTranslateInfinityIso (coordinateTranslate E s) t p).hom ≫
          (coordinateTranslateInfinityIso E s (p - t)).hom ≫
            eqToHom (by congr 1; abel)) := by
      simp only [hp, eqToHom_refl, Category.id_comp, Category.comp_id,
        ← Category.assoc, coordinateTranslateInfinityIso_projection]

end CategoryTheory.SpectralSequence
