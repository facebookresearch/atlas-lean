/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralSequence.CoordinateTranslationHomology
import Mathlib.Tactic

/-! # Identity and composition of native page translations -/

@[expose] public section
noncomputable section
set_option autoImplicit false

universe u v

namespace CategoryTheory.SpectralSequence

open Category Limits

variable {C : Type u} [Category.{v} C] [Abelian C] {v₀ : ℤ × ℤ}

/-- Translation by zero is the original native page. -/
def coordinateTranslatePageZeroIso (K : HomologicalComplex C (ComplexShape.up' v₀)) :
    coordinateTranslatePage K 0 ≅ K :=
  HomologicalComplex.Hom.isoOfComponents
    (fun p => K.restrictionXIso (coordinateTranslationEmbedding v₀ 0) (by simp))
    (fun p q _ => by
      rw [K.restriction_d_eq (coordinateTranslationEmbedding v₀ 0) (by simp) (by simp)]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id])

/-- Two translations compose by adding their original coordinate displacements. -/
def coordinateTranslatePageAddIso (K : HomologicalComplex C (ComplexShape.up' v₀))
    (s t : ℤ × ℤ) :
    coordinateTranslatePage (coordinateTranslatePage K s) t ≅
      coordinateTranslatePage K (s + t) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun p => eqToIso (by
      change K.X ((p - t) - s) = K.X (p - (s + t))
      congr 1
      abel))
    (fun p q _ => by
      dsimp [coordinateTranslatePage, HomologicalComplex.restriction,
        coordinateTranslationEmbedding, ComplexShape.Embedding.mk', coordinateTranslation]
      have hp : (p - t) - s = p - (s + t) := by abel
      have hq : (q - t) - s = q - (s + t) := by abel
      simpa only [hp, hq, eqToIso_refl, Iso.refl_hom, Category.comp_id,
        Category.id_comp])

@[reassoc (attr := simp)]
theorem coordinateTranslatePageZeroIso_naturality
    {K L : HomologicalComplex C (ComplexShape.up' v₀)} (f : K ⟶ L) :
    coordinateTranslatePageMap f 0 ≫ (coordinateTranslatePageZeroIso L).hom =
      (coordinateTranslatePageZeroIso K).hom ≫ f := by
  ext p
  change (coordinateTranslatePageMap f 0).f p ≫
      (L.restrictionXIso (coordinateTranslationEmbedding v₀ 0) (by simp)).hom =
    (K.restrictionXIso (coordinateTranslationEmbedding v₀ 0) (by simp)).hom ≫ f.f p
  rw [HomologicalComplex.restrictionMap_f' f (coordinateTranslationEmbedding v₀ 0)
    (by simp)]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

@[reassoc (attr := simp)]
theorem coordinateTranslatePageAddIso_naturality
    {K L : HomologicalComplex C (ComplexShape.up' v₀)}
    (f : K ⟶ L) (s t : ℤ × ℤ) :
    coordinateTranslatePageMap (coordinateTranslatePageMap f s) t ≫
        (coordinateTranslatePageAddIso L s t).hom =
      (coordinateTranslatePageAddIso K s t).hom ≫ coordinateTranslatePageMap f (s + t) := by
  ext p
  dsimp [coordinateTranslatePageAddIso, coordinateTranslatePageMap,
    HomologicalComplex.restrictionMap, HomologicalComplex.Hom.isoOfComponents]
  have hp : (p - t) - s = p - (s + t) := by abel
  simpa only [hp, eqToIso_refl, Iso.refl_hom, Category.comp_id, Category.id_comp]

/-- Natural identity law for native page translation. -/
def coordinateTranslatePageZeroNatIso (v₀ : ℤ × ℤ) :
    coordinateTranslatePageFunctor (C := C) v₀ 0 ≅ 𝟭 _ :=
  NatIso.ofComponents coordinateTranslatePageZeroIso coordinateTranslatePageZeroIso_naturality

/-- Natural ordered composition law for native page translation. -/
def coordinateTranslatePageAddNatIso (v₀ s t : ℤ × ℤ) :
    coordinateTranslatePageFunctor (C := C) v₀ s ⋙
        coordinateTranslatePageFunctor (C := C) v₀ t ≅
      coordinateTranslatePageFunctor (C := C) v₀ (s + t) :=
  NatIso.ofComponents (fun K => coordinateTranslatePageAddIso K s t)
    (fun f => coordinateTranslatePageAddIso_naturality f s t)

/-- Opposite translations return the original page without changing its maps. -/
def coordinateTranslatePageInverseIso (K : HomologicalComplex C (ComplexShape.up' v₀))
    (t : ℤ × ℤ) : coordinateTranslatePage (coordinateTranslatePage K t) (-t) ≅ K :=
  coordinateTranslatePageAddIso K t (-t) ≪≫
    eqToIso (by rw [add_neg_cancel]) ≪≫ coordinateTranslatePageZeroIso K

/-- Coordinate translation is an equivalence of native page categories. -/
def coordinateTranslatePageEquivalence (v₀ t : ℤ × ℤ) :
    HomologicalComplex C (ComplexShape.up' v₀) ≌
      HomologicalComplex C (ComplexShape.up' v₀) where
  functor := coordinateTranslatePageFunctor v₀ t
  inverse := coordinateTranslatePageFunctor v₀ (-t)
  unitIso :=
    (coordinateTranslatePageAddNatIso v₀ t (-t) ≪≫
      eqToIso (by rw [add_neg_cancel]) ≪≫ coordinateTranslatePageZeroNatIso v₀).symm
  counitIso :=
    coordinateTranslatePageAddNatIso v₀ (-t) t ≪≫
      eqToIso (by rw [neg_add_cancel]) ≪≫ coordinateTranslatePageZeroNatIso v₀
  functor_unitIso_comp K := by
    ext p
    dsimp [coordinateTranslatePageAddNatIso, coordinateTranslatePageZeroNatIso,
      coordinateTranslatePageAddIso, coordinateTranslatePageZeroIso,
      coordinateTranslatePageFunctor, HomologicalComplex.restrictionMap,
      HomologicalComplex.Hom.isoOfComponents, HomologicalComplex.restrictionXIso,
      coordinateTranslationEmbedding, ComplexShape.Embedding.mk', coordinateTranslation]
    simp

@[reassoc]
theorem coordinateTranslatePageAddIso_component_eqToHom
    (K : HomologicalComplex C (ComplexShape.up' v₀)) (s t p : ℤ × ℤ) :
    (coordinateTranslatePageAddIso K s t).hom.f p =
      eqToHom (congrArg K.X (show (p - t) - s = p - (s + t) by abel)) := rfl

end CategoryTheory.SpectralSequence
