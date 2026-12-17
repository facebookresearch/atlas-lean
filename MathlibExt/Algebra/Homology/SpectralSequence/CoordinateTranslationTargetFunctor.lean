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

/-! # Coordinate translation commutes with actual degreewise coefficient functors

Only preservation of zero morphisms is required. The component maps of a
noninvertible natural transformation retain their original functor naturality square.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

universe uC vC uD vD

namespace CategoryTheory.SpectralSequence

open Category Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {v₀ : ℤ × ℤ}

/-- Degreewise coefficient application commutes with actual native coordinate restriction. -/
def coordinateTranslateTargetIso (F : C ⥤ D) [F.PreservesZeroMorphisms]
    (K : HomologicalComplex C (ComplexShape.up' v₀)) (t : ℤ × ℤ) :
    (F.mapHomologicalComplex (ComplexShape.up' v₀)).obj (coordinateTranslatePage K t) ≅
      coordinateTranslatePage ((F.mapHomologicalComplex (ComplexShape.up' v₀)).obj K) t :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (by intros; simp)

@[simp]
theorem coordinateTranslateTargetIso_hom_f (F : C ⥤ D) [F.PreservesZeroMorphisms]
    (K : HomologicalComplex C (ComplexShape.up' v₀)) (t p : ℤ × ℤ) :
    (coordinateTranslateTargetIso F K t).hom.f p = 𝟙 (F.obj (K.X (p - t))) := rfl

@[reassoc (attr := simp)]
theorem coordinateTranslateTargetIso_naturality
    (F : C ⥤ D) [F.PreservesZeroMorphisms]
    {K L : HomologicalComplex C (ComplexShape.up' v₀)} (f : K ⟶ L) (t : ℤ × ℤ) :
    (F.mapHomologicalComplex (ComplexShape.up' v₀)).map (coordinateTranslatePageMap f t) ≫
        (coordinateTranslateTargetIso F L t).hom =
      (coordinateTranslateTargetIso F K t).hom ≫
        coordinateTranslatePageMap
          ((F.mapHomologicalComplex (ComplexShape.up' v₀)).map f) t := by
  ext p
  change F.map (f.f (p - t)) ≫ 𝟙 _ = 𝟙 _ ≫ F.map (f.f (p - t))
  simp only [Category.comp_id, Category.id_comp]

/-- The two actual native functors have a natural coordinate-interchange isomorphism. -/
def coordinateTranslateTargetNatIso (F : C ⥤ D) [F.PreservesZeroMorphisms]
    (v₀ t : ℤ × ℤ) :
    coordinateTranslatePageFunctor (C := C) v₀ t ⋙ F.mapHomologicalComplex (ComplexShape.up' v₀) ≅
      F.mapHomologicalComplex (ComplexShape.up' v₀) ⋙
        coordinateTranslatePageFunctor (C := D) v₀ t :=
  NatIso.ofComponents (fun K => coordinateTranslateTargetIso F K t)
    (fun f => coordinateTranslateTargetIso_naturality F f t)

/-- Translation of the original native degreewise coefficient transformation. -/
abbrev coordinateTranslateTargetTransformation
    {F G : C ⥤ D} [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    (α : F ⟶ G) (K : HomologicalComplex C (ComplexShape.up' v₀)) (t : ℤ × ℤ) :
    coordinateTranslatePage ((F.mapHomologicalComplex (ComplexShape.up' v₀)).obj K) t ⟶
      coordinateTranslatePage ((G.mapHomologicalComplex (ComplexShape.up' v₀)).obj K) t :=
  coordinateTranslatePageMap ((α.mapHomologicalComplex (ComplexShape.up' v₀)).app K) t

@[simp]
theorem coordinateTranslateTargetTransformation_f
    {F G : C ⥤ D} [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    (α : F ⟶ G) (K : HomologicalComplex C (ComplexShape.up' v₀)) (t p : ℤ × ℤ) :
    (coordinateTranslateTargetTransformation α K t).f p = α.app (K.X (p - t)) := rfl

@[reassoc (attr := simp)]
theorem coordinateTranslateTargetTransformation_naturality
    {F G : C ⥤ D} [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    (α : F ⟶ G) {K L : HomologicalComplex C (ComplexShape.up' v₀)}
    (f : K ⟶ L) (t : ℤ × ℤ) :
    coordinateTranslatePageMap ((F.mapHomologicalComplex (ComplexShape.up' v₀)).map f) t ≫
        coordinateTranslateTargetTransformation α L t =
      coordinateTranslateTargetTransformation α K t ≫
        coordinateTranslatePageMap ((G.mapHomologicalComplex (ComplexShape.up' v₀)).map f) t := by
  ext p
  exact α.naturality (f.f (p - t))

@[simp]
theorem coordinateTranslateTargetTransformation_id
    (F : C ⥤ D) [F.PreservesZeroMorphisms]
    (K : HomologicalComplex C (ComplexShape.up' v₀)) (t : ℤ × ℤ) :
    coordinateTranslateTargetTransformation (𝟙 F) K t = 𝟙 _ := by ext p; rfl

@[simp]
theorem coordinateTranslateTargetTransformation_comp
    {F G H : C ⥤ D} [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    [H.PreservesZeroMorphisms] (α : F ⟶ G) (β : G ⟶ H)
    (K : HomologicalComplex C (ComplexShape.up' v₀)) (t : ℤ × ℤ) :
    coordinateTranslateTargetTransformation (α ≫ β) K t =
      coordinateTranslateTargetTransformation α K t ≫
        coordinateTranslateTargetTransformation β K t := by ext p; rfl

end CategoryTheory.SpectralSequence
