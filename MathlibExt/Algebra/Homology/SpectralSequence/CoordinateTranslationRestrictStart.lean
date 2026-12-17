/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralSequence.CoordinateTranslationCoherence
public import MathlibExt.Algebra.Homology.SpectralSequence.RestrictStartCoherence

/-! # Coordinate translation and actual starting-page restriction

Both operations retain the same original page complexes, component maps and
successor homology charts. Their order therefore agrees on the native sequence
and on each arbitrary native morphism.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

universe u v

namespace CategoryTheory.SpectralSequence

open Category

variable {C : Type u} [Category.{v} C] [Abelian C]
  {w : ℤ → ℤ × ℤ} {r₀ r₁ r₂ : ℤ}

/-- Starting-page restriction commutes with actual native coordinate translation. -/
@[simp]
theorem coordinateTranslate_restrictStart
    (E : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀)
    (h : r₀ ≤ r₁) (t : ℤ × ℤ) :
    coordinateTranslate (E.restrictStart h) t = (coordinateTranslate E t).restrictStart h := rfl

/-- The commuting square uses the same original native page morphisms. -/
@[simp]
theorem coordinateTranslateMap_restrictStartMap
    {E F : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀}
    (f : E ⟶ F) (h : r₀ ≤ r₁) (t : ℤ × ℤ) :
    coordinateTranslateMap (restrictStartMap f h) t =
      restrictStartMap (coordinateTranslateMap f t) h := by
  apply SpectralSequence.hom_ext
  intro r hr
  rfl

/-- Actual translation and restriction functors commute with no added model choice. -/
theorem coordinateTranslateFunctor_restrictStartFunctor
    (h : r₀ ≤ r₁) (t : ℤ × ℤ) :
    coordinateTranslateFunctor (C := C) w r₀ t ⋙ restrictStartFunctor h =
      restrictStartFunctor h ⋙ coordinateTranslateFunctor (C := C) w r₁ t := rfl

/-- The zero-translation native chart restricts to the same chart on the retained pages. -/
theorem coordinateTranslateZeroIso_restrictStartMap
    (E : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀) (h : r₀ ≤ r₁) :
    restrictStartMap (coordinateTranslateZeroIso E).hom h =
      (coordinateTranslateZeroIso (E.restrictStart h)).hom := by
  apply SpectralSequence.hom_ext
  intro r hr
  rfl

/-- The two-translation native sum chart retains the original restricted page components. -/
theorem coordinateTranslateAddIso_restrictStartMap
    (E : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀)
    (h : r₀ ≤ r₁) (s t : ℤ × ℤ) :
    restrictStartMap (coordinateTranslateAddIso E s t).hom h =
      (coordinateTranslateAddIso (E.restrictStart h) s t).hom := by
  apply SpectralSequence.hom_ext
  intro r hr
  rfl

/-- Opposite coordinate translations retain the same actual restricted inverse-reader chart. -/
theorem coordinateTranslateInverseIso_restrictStartMap
    (E : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀)
    (h : r₀ ≤ r₁) (t : ℤ × ℤ) :
    restrictStartMap (coordinateTranslateInverseIso E t).hom h =
      (coordinateTranslateInverseIso (E.restrictStart h) t).hom := by
  apply SpectralSequence.hom_ext
  intro r hr
  rfl

/-- Two original restrictions and two original translations use the same final native pages. -/
theorem coordinateTranslate_restrictStart_trans_add
    (E : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀)
    (h₀₁ : r₀ ≤ r₁) (h₁₂ : r₁ ≤ r₂) (s t : ℤ × ℤ) :
    (coordinateTranslate (coordinateTranslate E s) t).restrictStart (h₀₁.trans h₁₂) =
      coordinateTranslate (coordinateTranslate
        ((E.restrictStart h₀₁).restrictStart h₁₂) s) t := rfl

end CategoryTheory.SpectralSequence
