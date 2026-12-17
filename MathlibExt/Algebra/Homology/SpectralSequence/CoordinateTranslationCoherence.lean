/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralSequence.CoordinateTranslation
public import MathlibExt.Algebra.Homology.SpectralSequence.NativePagewiseIso
public import MathlibExt.Algebra.Homology.SpectralSequence.CoordinateTranslationHomologyCoherence
import Mathlib.Tactic

/-! # Natural identity and addition laws for translated native spectral sequences -/

@[expose] public section
noncomputable section
set_option autoImplicit false

universe u v

namespace CategoryTheory.SpectralSequence

open Category Limits

variable {C : Type u} [Category.{v} C] [Abelian C]
  {w : ℤ → ℤ × ℤ} {r₀ : ℤ}

/-- Zero displacement is naturally isomorphic to the original native sequence. -/
def coordinateTranslateZeroIso
    (E : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀) :
    coordinateTranslate E 0 ≅ E :=
  nativePagewiseIso (fun r hr => coordinateTranslatePageZeroIso (E.page r hr))
    (fun r r' p hrr' hr => by
      rw [coordinateTranslateHomologyIso_zero]
      simp only [coordinateTranslate_iso_hom, sub_zero, eqToHom_refl,
        Category.comp_id, coordinateTranslatePageZeroIso_component])

/-- Ordered coordinate displacements compose by their actual sum. -/
def coordinateTranslateAddIso
    (E : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀) (s t : ℤ × ℤ) :
    coordinateTranslate (coordinateTranslate E s) t ≅ coordinateTranslate E (s + t) :=
  nativePagewiseIso (fun r hr => coordinateTranslatePageAddIso (E.page r hr) s t)
    (fun r r' p hrr' hr => by
      let K := E.page r hr
      let L := E.page r' (by omega)
      have hp : (p - t) - s = p - (s + t) := by abel
      have he := eqToHom_iso_hom_naturality
        (fun q => E.iso r r' q hrr' hr) hp
      change HomologicalComplex.homologyMap (coordinateTranslatePageAddIso K s t).hom p ≫
          ((coordinateTranslateHomologyIso K (s + t) p).hom ≫
            (E.iso r r' (p - (s + t)) hrr' hr).hom) =
        ((coordinateTranslateHomologyIso (coordinateTranslatePage K s) t p).hom ≫
          (coordinateTranslateHomologyIso K s (p - t)).hom ≫
            (E.iso r r' ((p - t) - s) hrr' hr).hom) ≫
              (coordinateTranslatePageAddIso L s t).hom.f p
      calc
        HomologicalComplex.homologyMap (coordinateTranslatePageAddIso K s t).hom p ≫
            ((coordinateTranslateHomologyIso K (s + t) p).hom ≫
              (E.iso r r' (p - (s + t)) hrr' hr).hom) =
            (coordinateTranslateHomologyIso (coordinateTranslatePage K s) t p).hom ≫
              (coordinateTranslateHomologyIso K s (p - t)).hom ≫
                eqToHom (by congr 1; exact hp) ≫
                  (E.iso r r' (p - (s + t)) hrr' hr).hom := by
          rw [← Category.assoc, coordinateTranslateHomologyIso_add]
          simp only [Category.assoc]
        _ = ((coordinateTranslateHomologyIso (coordinateTranslatePage K s) t p).hom ≫
              (coordinateTranslateHomologyIso K s (p - t)).hom ≫
                (E.iso r r' ((p - t) - s) hrr' hr).hom) ≫
                  (coordinateTranslatePageAddIso L s t).hom.f p := by
          simp only [Category.assoc]
          rw [← he]
          have hx := coordinateTranslatePageAddIso_component L s t p
          dsimp [coordinateTranslatePageAtIso, HomologicalComplex.restrictionXIso] at hx
          simpa only [eqToIso_refl, Iso.refl_hom, Category.comp_id,
            Category.id_comp, Category.assoc] using
            congrArg (fun f =>
              (coordinateTranslateHomologyIso (coordinateTranslatePage K s) t p).hom ≫
                (coordinateTranslateHomologyIso K s (p - t)).hom ≫
                  (E.iso r r' ((p - t) - s) hrr' hr).hom ≫ f) hx.symm)

@[reassoc (attr := simp)]
theorem coordinateTranslateZeroIso_naturality
    {E F : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀} (f : E ⟶ F) :
    coordinateTranslateMap f 0 ≫ (coordinateTranslateZeroIso F).hom =
      (coordinateTranslateZeroIso E).hom ≫ f := by
  apply SpectralSequence.hom_ext
  intro r hr
  exact coordinateTranslatePageZeroIso_naturality (f.hom r hr)

@[reassoc (attr := simp)]
theorem coordinateTranslateAddIso_naturality
    {E F : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀}
    (f : E ⟶ F) (s t : ℤ × ℤ) :
    coordinateTranslateMap (coordinateTranslateMap f s) t ≫
        (coordinateTranslateAddIso F s t).hom =
      (coordinateTranslateAddIso E s t).hom ≫ coordinateTranslateMap f (s + t) := by
  apply SpectralSequence.hom_ext
  intro r hr
  exact coordinateTranslatePageAddIso_naturality (f.hom r hr) s t

/-- The translation action has a natural identity isomorphism. -/
def coordinateTranslateZeroNatIso (w : ℤ → ℤ × ℤ) (r₀ : ℤ) :
    coordinateTranslateFunctor (C := C) w r₀ 0 ≅ 𝟭 _ :=
  NatIso.ofComponents coordinateTranslateZeroIso coordinateTranslateZeroIso_naturality

/-- The translation action has a natural ordered addition isomorphism. -/
def coordinateTranslateAddNatIso (w : ℤ → ℤ × ℤ) (r₀ : ℤ) (s t : ℤ × ℤ) :
    coordinateTranslateFunctor (C := C) w r₀ s ⋙
        coordinateTranslateFunctor (C := C) w r₀ t ≅
      coordinateTranslateFunctor (C := C) w r₀ (s + t) :=
  NatIso.ofComponents (fun E => coordinateTranslateAddIso E s t)
    (fun f => coordinateTranslateAddIso_naturality f s t)

/-- Translation followed by its opposite returns the original native sequence. -/
def coordinateTranslateInverseIso
    (E : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀) (t : ℤ × ℤ) :
    coordinateTranslate (coordinateTranslate E t) (-t) ≅ E :=
  coordinateTranslateAddIso E t (-t) ≪≫
    eqToIso (by rw [add_neg_cancel]) ≪≫ coordinateTranslateZeroIso E

end CategoryTheory.SpectralSequence
