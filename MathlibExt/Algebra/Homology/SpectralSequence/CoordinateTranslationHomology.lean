/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralSequence.CoordinateTranslationPage
import Mathlib.Tactic

/-! # Natural homology readout of translated native pages -/

@[expose] public section
noncomputable section
set_option autoImplicit false

universe u v

namespace CategoryTheory.SpectralSequence

open Category Limits

variable {C : Type u} [Category.{v} C] [Abelian C]
  {v₀ : ℤ × ℤ}

/-- The actual component chart at an arbitrary translated coordinate. -/
def coordinateTranslatePageAtIso (K : HomologicalComplex C (ComplexShape.up' v₀))
    (t p : ℤ × ℤ) : (coordinateTranslatePage K t).X p ≅ K.X (p - t) :=
  K.restrictionXIso (coordinateTranslationEmbedding v₀ t) rfl

/-- Translation identifies the kernels of the original and translated differentials. -/
def coordinateTranslateCyclesIso (K : HomologicalComplex C (ComplexShape.up' v₀))
    (t p : ℤ × ℤ) : (coordinateTranslatePage K t).cycles p ≅ K.cycles (p - t) :=
  K.restrictionCyclesIso (coordinateTranslationEmbedding v₀ t)
    p (p + v₀) (up'_next v₀ p) rfl
    (by simp only [coordinateTranslationEmbedding_f]; abel) (up'_next v₀ (p - t))

/-- Native restriction homology identifies the translated page with the original page. -/
def coordinateTranslateHomologyIso (K : HomologicalComplex C (ComplexShape.up' v₀))
    (t p : ℤ × ℤ) : (coordinateTranslatePage K t).homology p ≅
      K.homology (p - t) :=
  K.restrictionHomologyIso (coordinateTranslationEmbedding v₀ t)
    (p - v₀) p (p + v₀) (up'_prev v₀ p) (up'_next v₀ p)
    (by simp only [coordinateTranslationEmbedding_f]; abel) rfl
    (by simp only [coordinateTranslationEmbedding_f]; abel)
    (up'_prev v₀ (p - t)) (up'_next v₀ (p - t))

@[reassoc (attr := simp)]
theorem coordinateTranslateCyclesIso_hom_iCycles
    (K : HomologicalComplex C (ComplexShape.up' v₀)) (t p : ℤ × ℤ) :
    (coordinateTranslateCyclesIso K t p).hom ≫ K.iCycles (p - t) =
      (coordinateTranslatePage K t).iCycles p ≫
        (coordinateTranslatePageAtIso K t p).hom := by
  exact K.restrictionCyclesIso_hom_iCycles (coordinateTranslationEmbedding v₀ t)
    p (p + v₀) (up'_next v₀ p) rfl
    (by simp only [coordinateTranslationEmbedding_f]; abel) (up'_next v₀ (p - t))

@[reassoc (attr := simp)]
theorem coordinateTranslateHomologyIso_homologyπ
    (K : HomologicalComplex C (ComplexShape.up' v₀)) (t p : ℤ × ℤ) :
    (coordinateTranslatePage K t).homologyπ p ≫
        (coordinateTranslateHomologyIso K t p).hom =
      (coordinateTranslateCyclesIso K t p).hom ≫ K.homologyπ (p - t) := by
  exact K.homologyπ_restrictionHomologyIso_hom (coordinateTranslationEmbedding v₀ t)
    (p - v₀) p (p + v₀) (up'_prev v₀ p) (up'_next v₀ p)
    (by simp only [coordinateTranslationEmbedding_f]; abel) rfl
    (by simp only [coordinateTranslationEmbedding_f]; abel)
    (up'_prev v₀ (p - t)) (up'_next v₀ (p - t))

@[reassoc (attr := simp)]
theorem coordinateTranslatePageAtIso_naturality
    {K L : HomologicalComplex C (ComplexShape.up' v₀)}
    (f : K ⟶ L) (t p : ℤ × ℤ) :
    (coordinateTranslatePageMap f t).f p ≫
        (coordinateTranslatePageAtIso L t p).hom =
      (coordinateTranslatePageAtIso K t p).hom ≫ f.f (p - t) := by
  rw [HomologicalComplex.restrictionMap_f' f (coordinateTranslationEmbedding v₀ t) rfl]
  simp only [coordinateTranslatePageAtIso, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

@[reassoc (attr := simp)]
theorem coordinateTranslateCyclesIso_naturality
    {K L : HomologicalComplex C (ComplexShape.up' v₀)}
    (f : K ⟶ L) (t p : ℤ × ℤ) :
    HomologicalComplex.cyclesMap (coordinateTranslatePageMap f t) p ≫
        (coordinateTranslateCyclesIso L t p).hom =
      (coordinateTranslateCyclesIso K t p).hom ≫
        HomologicalComplex.cyclesMap f (p - t) := by
  apply (cancel_mono (L.iCycles (p - t))).1
  simp only [Category.assoc, coordinateTranslateCyclesIso_hom_iCycles,
    HomologicalComplex.cyclesMap_i, HomologicalComplex.cyclesMap_i_assoc,
    coordinateTranslatePageAtIso_naturality]

@[reassoc (attr := simp)]
theorem coordinateTranslateHomologyIso_naturality
    {K L : HomologicalComplex C (ComplexShape.up' v₀)}
    (f : K ⟶ L) (t p : ℤ × ℤ) :
    HomologicalComplex.homologyMap (coordinateTranslatePageMap f t) p ≫
        (coordinateTranslateHomologyIso L t p).hom =
      (coordinateTranslateHomologyIso K t p).hom ≫
        HomologicalComplex.homologyMap f (p - t) := by
  apply (cancel_epi ((coordinateTranslatePage K t).homologyπ p)).1
  calc
    (coordinateTranslatePage K t).homologyπ p ≫
        (HomologicalComplex.homologyMap (coordinateTranslatePageMap f t) p ≫
          (coordinateTranslateHomologyIso L t p).hom) =
        HomologicalComplex.cyclesMap (coordinateTranslatePageMap f t) p ≫
          (coordinateTranslateCyclesIso L t p).hom ≫ L.homologyπ (p - t) := by
      rw [← Category.assoc, HomologicalComplex.homologyπ_naturality,
        Category.assoc, coordinateTranslateHomologyIso_homologyπ]
    _ = (coordinateTranslateCyclesIso K t p).hom ≫
        HomologicalComplex.cyclesMap f (p - t) ≫ L.homologyπ (p - t) := by
      rw [← Category.assoc, coordinateTranslateCyclesIso_naturality, Category.assoc]
    _ = (coordinateTranslatePage K t).homologyπ p ≫
        ((coordinateTranslateHomologyIso K t p).hom ≫
          HomologicalComplex.homologyMap f (p - t)) := by
      rw [← HomologicalComplex.homologyπ_naturality, ← Category.assoc,
        ← coordinateTranslateHomologyIso_homologyπ, Category.assoc]

/-- Homology readout is a natural isomorphism for the actual translation functor. -/
def coordinateTranslateHomologyNatIso (v₀ t p : ℤ × ℤ) :
    coordinateTranslatePageFunctor (C := C) v₀ t ⋙
        HomologicalComplex.homologyFunctor C (ComplexShape.up' v₀) p ≅
      HomologicalComplex.homologyFunctor C (ComplexShape.up' v₀) (p - t) :=
  NatIso.ofComponents (fun K => coordinateTranslateHomologyIso K t p)
    (fun f => coordinateTranslateHomologyIso_naturality f t p)

end CategoryTheory.SpectralSequence
