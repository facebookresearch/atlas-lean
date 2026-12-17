/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralSequence.CoordinateTranslationInfinity
import Mathlib.Tactic

/-! # Original-coordinate and total-degree readouts of native translation -/

@[expose] public section
noncomputable section
set_option autoImplicit false

universe u v

namespace CategoryTheory.SpectralSequence

open Category Limits

variable {C : Type u} [Category.{v} C] [Abelian C]
  {w : ℤ → ℤ × ℤ} {r₀ : ℤ}

/-- The component at the translated original position is the original native component. -/
def coordinateTranslateOriginalXIso
    (E : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀)
    (t p : ℤ × ℤ) (r : ℤ) (hr : r₀ ≤ r) :
    ((coordinateTranslate E t).page r hr).X (p + t) ≅ (E.page r hr).X p :=
  coordinateTranslatePageXIso (E.page r hr) t p

@[reassoc (attr := simp)]
theorem coordinateTranslateOriginalXIso_naturality
    {E F : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀}
    (f : E ⟶ F) (t p : ℤ × ℤ) (r : ℤ) (hr : r₀ ≤ r) :
    ((coordinateTranslateMap f t).hom r hr).f (p + t) ≫
        (coordinateTranslateOriginalXIso F t p r hr).hom =
      (coordinateTranslateOriginalXIso E t p r hr).hom ≫ (f.hom r hr).f p :=
  coordinateTranslatePageMap_f (f.hom r hr) t p

/-- Translation changes total degree by precisely the sum of the two displacements. -/
theorem coordinateTranslate_total_degree (p t : ℤ × ℤ) :
    (p + t).1 + (p + t).2 = (p.1 + p.2) + (t.1 + t.2) := by
  change (p.1 + t.1) + (p.2 + t.2) = (p.1 + p.2) + (t.1 + t.2)
  abel

/-- The cohomological differential increases translated total degree by one. -/
theorem coordinateTranslate_differential_total_degree (p t : ℤ × ℤ) (r : ℤ) :
    (p + t + (r, 1 - r)).1 + (p + t + (r, 1 - r)).2 =
      (p + t).1 + (p + t).2 + 1 := by
  change ((p.1 + t.1) + r) + ((p.2 + t.2) + (1 - r)) =
    (p.1 + t.1) + (p.2 + t.2) + 1
  omega

variable [LocallySmall.{v} C] [WellPowered.{v} C]
  [HasWidePullbacks.{v} C] [HasCoproducts.{v} C]

/-- Genuine infinity at the translated original position reads the original genuine quotient. -/
def coordinateTranslateOriginalInfinityIso
    (E : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀) (t p : ℤ × ℤ) :
    nativeInfinityPage (coordinateTranslate E t) (p + t) ≅ nativeInfinityPage E p :=
  coordinateTranslateInfinityIso E t (p + t) ≪≫ eqToIso (by rw [add_sub_cancel_right])

@[reassoc (attr := simp)]
theorem coordinateTranslateOriginalInfinityIso_naturality
    {E F : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀}
    (f : E ⟶ F) (t p : ℤ × ℤ) :
    nativeInfinityMap (coordinateTranslateMap f t) (p + t) ≫
        (coordinateTranslateOriginalInfinityIso F t p).hom =
      (coordinateTranslateOriginalInfinityIso E t p).hom ≫ nativeInfinityMap f p := by
  dsimp [coordinateTranslateOriginalInfinityIso]
  rw [← Category.assoc, coordinateTranslateInfinityIso_naturality]
  simp only [add_sub_cancel_right, eqToIso_refl, Iso.refl_hom,
    Category.comp_id, Category.assoc]

end CategoryTheory.SpectralSequence
