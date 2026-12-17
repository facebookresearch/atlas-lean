/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralSequence.CoordinateTranslationEmbedding
import Mathlib.Tactic

/-! # Translation of native pages and their component maps

Translation by `t` places the original component at `p` in coordinate `p+t`.
The differential vector is retained, including its sign and its two coordinates.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

universe u v

namespace CategoryTheory.SpectralSequence

open Category Limits

variable {C : Type u} [Category.{v} C] [Abelian C]
  {v₀ : ℤ × ℤ}

/-- Native restriction along the inverse coordinate translation. -/
def coordinateTranslatePage (K : HomologicalComplex C (ComplexShape.up' v₀))
    (t : ℤ × ℤ) : HomologicalComplex C (ComplexShape.up' v₀) :=
  K.restriction (coordinateTranslationEmbedding v₀ t)

/-- The translated page component reads the original component at the translated index. -/
def coordinateTranslatePageXIso (K : HomologicalComplex C (ComplexShape.up' v₀))
    (t p : ℤ × ℤ) : (coordinateTranslatePage K t).X (p + t) ≅ K.X p :=
  K.restrictionXIso (coordinateTranslationEmbedding v₀ t) (by simp)

/-- Translation of an actual native page morphism. -/
def coordinateTranslatePageMap {K L : HomologicalComplex C (ComplexShape.up' v₀)}
    (f : K ⟶ L) (t : ℤ × ℤ) :
    coordinateTranslatePage K t ⟶ coordinateTranslatePage L t :=
  HomologicalComplex.restrictionMap f (coordinateTranslationEmbedding v₀ t)

@[simp]
theorem coordinateTranslatePageMap_id (K : HomologicalComplex C (ComplexShape.up' v₀))
    (t : ℤ × ℤ) : coordinateTranslatePageMap (𝟙 K) t = 𝟙 _ := rfl

@[simp]
theorem coordinateTranslatePageMap_comp
    {K L N : HomologicalComplex C (ComplexShape.up' v₀)}
    (f : K ⟶ L) (g : L ⟶ N) (t : ℤ × ℤ) :
    coordinateTranslatePageMap (f ≫ g) t =
      coordinateTranslatePageMap f t ≫ coordinateTranslatePageMap g t := rfl

@[reassoc (attr := simp)]
theorem coordinateTranslatePageMap_f
    {K L : HomologicalComplex C (ComplexShape.up' v₀)}
    (f : K ⟶ L) (t p : ℤ × ℤ) :
    (coordinateTranslatePageMap f t).f (p + t) ≫
        (coordinateTranslatePageXIso L t p).hom =
      (coordinateTranslatePageXIso K t p).hom ≫ f.f p := by
  rw [HomologicalComplex.restrictionMap_f' f
    (coordinateTranslationEmbedding v₀ t) (by simp)]
  simp only [coordinateTranslatePageXIso, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

@[reassoc]
theorem coordinateTranslatePage_d
    (K : HomologicalComplex C (ComplexShape.up' v₀)) (t p q : ℤ × ℤ) :
    (coordinateTranslatePage K t).d (p + t) (q + t) =
      (coordinateTranslatePageXIso K t p).hom ≫ K.d p q ≫
        (coordinateTranslatePageXIso K t q).inv :=
  K.restriction_d_eq (coordinateTranslationEmbedding v₀ t) (by simp) (by simp)

/-- The native page translation functor. -/
def coordinateTranslatePageFunctor (v₀ t : ℤ × ℤ) :
    HomologicalComplex C (ComplexShape.up' v₀) ⥤
      HomologicalComplex C (ComplexShape.up' v₀) :=
  (coordinateTranslationEmbedding v₀ t).restrictionFunctor C

instance coordinateTranslatePageFunctor_additive (v₀ t : ℤ × ℤ) :
    (coordinateTranslatePageFunctor (C := C) v₀ t).Additive := by
  dsimp [coordinateTranslatePageFunctor]
  infer_instance

@[simp]
theorem coordinateTranslatePageMap_zero
    (K L : HomologicalComplex C (ComplexShape.up' v₀)) (t : ℤ × ℤ) :
    coordinateTranslatePageMap (0 : K ⟶ L) t = 0 := by
  ext p
  rfl

theorem coordinateTranslatePageMap_add
    {K L : HomologicalComplex C (ComplexShape.up' v₀)}
    (f g : K ⟶ L) (t : ℤ × ℤ) :
    coordinateTranslatePageMap (f + g) t =
      coordinateTranslatePageMap f t + coordinateTranslatePageMap g t := by
  ext p
  rfl

end CategoryTheory.SpectralSequence
