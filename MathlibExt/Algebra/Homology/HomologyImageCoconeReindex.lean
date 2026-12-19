/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomologyImageCocone
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-!
# Reindexing the native homology-image diagram of an original cocone

Precomposition by an arbitrary index functor preserves the native image of the
homology-leg natural transformation. The comparison retains the original image
inclusion, projection and pointwise-image reader. compatible diagram and
target chain maps commute with this comparison, including noninvertible maps.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe uC vC uJ vJ uJ' vJ' uJ'' vJ'' uI

namespace HomologicalComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {J : Type uJ} [Category.{vJ} J] {J' : Type uJ'} [Category.{vJ'} J']
  {J'' : Type uJ''} [Category.{vJ''} J'']
  {ι : Type uI} {c : ComplexShape ι}
  {F G : J ⥤ HomologicalComplex C c}

/-- Reindexing retains the native homology-leg transformation. -/
theorem homologyImageLeg_whisker (s : Cocone F) (U : J' ⥤ J) (i : ι) :
    homologyImageLeg (s.whisker U) i = Functor.whiskerLeft U (homologyImageLeg s i) := by
  apply NatTrans.ext
  funext j
  rfl

/-- The original homology-image diagram commutes with arbitrary index reindexing. -/
def homologyImageReindexIso (s : Cocone F) (U : J' ⥤ J) (i : ι) :
    homologyImageDiagram (s.whisker U) i ≅ U ⋙ homologyImageDiagram s i :=
  PreservesImage.iso ((Functor.whiskeringLeft J' J C).obj U) (homologyImageLeg s i)

/-- The reindexing comparison retains the original native image inclusion. -/
@[reassoc]
theorem homologyImageReindexIso_hom_inclusion (s : Cocone F) (U : J' ⥤ J) (i : ι) :
    (homologyImageReindexIso s U i).hom ≫
        Functor.whiskerLeft U (homologyImageInclusion s i) =
      homologyImageInclusion (s.whisker U) i :=
  PreservesImage.hom_comp_map_image_ι
    ((Functor.whiskeringLeft J' J C).obj U) (homologyImageLeg s i)

/-- The same reindexing comparison retains the original image projection. -/
@[reassoc]
theorem homologyImageReindexIso_projection (s : Cocone F) (U : J' ⥤ J) (i : ι) :
    homologyImageProjection (s.whisker U) i ≫ (homologyImageReindexIso s U i).hom =
      Functor.whiskerLeft U (homologyImageProjection s i) :=
  PreservesImage.factorThruImage_comp_hom
    ((Functor.whiskeringLeft J' J C).obj U) (homologyImageLeg s i)

/-- Every reindexed inclusion reads the original homology target. -/
@[reassoc]
theorem homologyImageReindexIso_hom_inclusion_app
    (s : Cocone F) (U : J' ⥤ J) (i : ι) (j : J') :
    (homologyImageReindexIso s U i).hom.app j ≫
        (homologyImageInclusion s i).app (U.obj j) =
      (homologyImageInclusion (s.whisker U) i).app j :=
  NatTrans.congr_app (homologyImageReindexIso_hom_inclusion s U i) j

/-- The pointwise-image reader is unchanged by reindexing. -/
@[reassoc]
theorem homologyImageReindexIso_pointwise (s : Cocone F) (U : J' ⥤ J) (i : ι) (j : J') :
    (homologyImageReindexIso s U i).hom.app j ≫
        (homologyImagePointwiseIso s i (U.obj j)).hom =
      (homologyImagePointwiseIso (s.whisker U) i j).hom := by
  apply (cancel_mono (image.ι (homologyMap (s.ι.app (U.obj j)) i))).1
  simp only [Category.assoc, homologyImagePointwiseIso_hom_ι,
    homologyImageReindexIso_hom_inclusion_app]

/-- compatible diagram and target chain maps commute with reindexing. -/
@[reassoc]
theorem homologyImageReindexIso_map_naturality
    (s : Cocone F) (t : Cocone G) (η : F ⟶ G) (f : s.pt ⟶ t.pt)
    (h : ∀ j : J, η.app j ≫ t.ι.app j = s.ι.app j ≫ f)
    (U : J' ⥤ J) (i : ι) :
    homologyImageMap (s.whisker U) (t.whisker U) (Functor.whiskerLeft U η) f
        (fun j ↦ h (U.obj j)) i ≫ (homologyImageReindexIso t U i).hom =
      (homologyImageReindexIso s U i).hom ≫
        Functor.whiskerLeft U (homologyImageMap s t η f h i) := by
  apply NatTrans.ext
  funext j
  apply (cancel_mono ((homologyImageInclusion t i).app (U.obj j))).1
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Category.assoc,
    homologyImageReindexIso_hom_inclusion_app,
    homologyImageReindexIso_hom_inclusion_app_assoc,
    homologyImageMap_inclusion_app]

/-- Identity reindexing gives the identity of the original image diagram. -/
theorem homologyImageReindexIso_id (s : Cocone F) (i : ι) :
    homologyImageReindexIso s (𝟭 J) i = Iso.refl (homologyImageDiagram s i) := by
  apply Iso.ext
  apply (cancel_mono (homologyImageInclusion s i)).1
  simpa only [Category.id_comp] using
    homologyImageReindexIso_hom_inclusion s (𝟭 J) i

/-- Composition of index functors preserves the same native reindexing comparison. -/
theorem homologyImageReindexIso_comp (s : Cocone F) (U : J' ⥤ J) (V : J'' ⥤ J') (i : ι) :
    homologyImageReindexIso s (V ⋙ U) i =
      homologyImageReindexIso (s.whisker U) V i ≪≫
        Functor.isoWhiskerLeft V (homologyImageReindexIso s U i) := by
  apply Iso.ext
  apply NatTrans.ext
  funext j
  apply (cancel_mono ((homologyImageInclusion s i).app (U.obj (V.obj j)))).1
  simp only [Iso.trans_hom, Functor.isoWhiskerLeft_hom, NatTrans.comp_app,
    Functor.whiskerLeft_app, Category.assoc, homologyImageReindexIso_hom_inclusion_app,
    homologyImageReindexIso_hom_inclusion_app_assoc]

end HomologicalComplex
