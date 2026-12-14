/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomologyImageCoconeCoefficientFamilies

/-!
# Coherence of reindexing and exact coefficient transport

The two native comparisons commute on the original image diagram: reindex
then change coefficients, or change coefficients then reindex. Both routes retain
the original inclusion at every object. Arbitrary coefficient families
also reindex naturally, with the compatible native image maps on their arrows.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD uJ vJ uJ' vJ' uK vK uI

namespace HomologicalComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {J : Type uJ} [Category.{vJ} J] {J' : Type uJ'} [Category.{vJ'} J']
  {ι : Type uI} {c : ComplexShape ι} {F : J ⥤ HomologicalComplex C c}

/-- Reindexing and exact coefficients commute through the original native image comparisons. -/
@[reassoc]
theorem homologyImageCoefficientIso_reindex
    (Φ : C ⥤ D) [Φ.PreservesZeroMorphisms]
    [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ]
    (s : Cocone F) (U : J' ⥤ J) (i : ι) :
    (homologyImageReindexIso ((Φ.mapHomologicalComplex c).mapCocone s) U i).hom ≫
        Functor.whiskerLeft U (homologyImageCoefficientIso Φ s i).hom =
      (homologyImageCoefficientIso Φ (s.whisker U) i).hom ≫
        Functor.whiskerRight (homologyImageReindexIso s U i).hom Φ := by
  apply NatTrans.ext
  funext j
  let sΦ := (Φ.mapHomologicalComplex c).mapCocone s
  change (homologyImageReindexIso sΦ U i).hom.app j ≫
      (homologyImageCoefficientIso Φ s i).hom.app (U.obj j) =
    (homologyImageCoefficientIso Φ (s.whisker U) i).hom.app j ≫
      Φ.map ((homologyImageReindexIso s U i).hom.app j)
  apply (cancel_mono (Φ.map ((homologyImageInclusion s i).app (U.obj j)))).1
  calc
    ((homologyImageReindexIso sΦ U i).hom.app j ≫
        (homologyImageCoefficientIso Φ s i).hom.app (U.obj j)) ≫
        Φ.map ((homologyImageInclusion s i).app (U.obj j)) =
        (homologyImageReindexIso sΦ U i).hom.app j ≫
          ((homologyImageInclusion sΦ i).app (U.obj j) ≫
            (mapHomologyFunctorIso i Φ).hom.app s.pt) := by
      rw [Category.assoc, homologyImageCoefficientIso_hom_inclusion_app]
    _ = (homologyImageInclusion (sΦ.whisker U) i).app j ≫
        (mapHomologyFunctorIso i Φ).hom.app s.pt := by
      rw [← Category.assoc, homologyImageReindexIso_hom_inclusion_app]
    _ = (homologyImageCoefficientIso Φ (s.whisker U) i).hom.app j ≫
        Φ.map ((homologyImageInclusion (s.whisker U) i).app j) :=
      (homologyImageCoefficientIso_hom_inclusion_app Φ (s.whisker U) i j).symm
    _ = (homologyImageCoefficientIso Φ (s.whisker U) i).hom.app j ≫
        Φ.map ((homologyImageReindexIso s U i).hom.app j ≫
          (homologyImageInclusion s i).app (U.obj j)) := by
      rw [homologyImageReindexIso_hom_inclusion_app]
    _ = ((homologyImageCoefficientIso Φ (s.whisker U) i).hom.app j ≫
        Φ.map ((homologyImageReindexIso s U i).hom.app j)) ≫
        Φ.map ((homologyImageInclusion s i).app (U.obj j)) := by
      rw [Φ.map_comp, Category.assoc]

variable {K : Type uK} [Category.{vK} K] (P : K ⥤ C ⥤ D)
  [∀ k : K, (P.obj k).PreservesZeroMorphisms]

/-- Coefficient families reindex naturally using their compatible image maps. -/
def homologyImageCoefficientFamilyReindexIso (s : Cocone F) (U : J' ⥤ J) (i : ι) :
    homologyImageCoefficientFamily P (s.whisker U) i ≅
      homologyImageCoefficientFamily P s i ⋙ (Functor.whiskeringLeft J' J D).obj U :=
  NatIso.ofComponents
    (fun k ↦ homologyImageReindexIso (((P.obj k).mapHomologicalComplex c).mapCocone s) U i)
    (fun {k l} f ↦ homologyImageReindexIso_map_naturality
      (((P.obj k).mapHomologicalComplex c).mapCocone s)
      (((P.obj l).mapHomologicalComplex c).mapCocone s)
      (Functor.whiskerLeft F ((P.map f).mapHomologicalComplex c))
      (((P.map f).mapHomologicalComplex c).app s.pt)
      (fun j ↦ homologyImageCoefficient_transformation_compatible
        (P.obj k) (P.obj l) s (P.map f) j) U i)

end HomologicalComplex
