/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.Functor
public import MathlibExt.Algebra.Homology.HomologyImageCoconeReindex
public import Mathlib.CategoryTheory.Functor.Const

/-!
# Exact coefficients for the native homology-image diagram of a cocone

The canonical homology comparison gives a square between the homology
legs of a mapped cocone and the coefficient images of its original legs. Native
image transport and image preservation turn this square into an isomorphism of
image diagrams. Its projection, inclusion and pointwise reader retain the
original maps. Compatible diagram and target chain maps may be noninvertible.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD uJ vJ uI

namespace HomologicalComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {J : Type uJ} [Category.{vJ} J] {ι : Type uI} {c : ComplexShape ι}
  {F G : J ⥤ HomologicalComplex C c}

variable (Φ : C ⥤ D) [Φ.PreservesZeroMorphisms]
  [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ]

/-- The canonical homology comparisons give the square of original cocone legs. -/
private def homologyImageCoefficientArrowIso (s : Cocone F) (i : ι) :
    Arrow.mk (homologyImageLeg ((Φ.mapHomologicalComplex c).mapCocone s) i) ≅
      Arrow.mk (Functor.whiskerRight (homologyImageLeg s i) Φ) :=
  Arrow.isoMk (Functor.isoWhiskerLeft F (mapHomologyFunctorIso i Φ))
    (((Functor.const J).mapIso ((mapHomologyFunctorIso i Φ).app s.pt)) ≪≫
      (Functor.constComp (s.pt.homology i) Φ).symm) (by
        apply NatTrans.ext
        funext j
        change (mapHomologyFunctorIso i Φ).hom.app (F.obj j) ≫
            Φ.map (homologyMap (s.ι.app j) i) =
          homologyMap ((Φ.mapHomologicalComplex c).map (s.ι.app j)) i ≫
            ((mapHomologyFunctorIso i Φ).hom.app s.pt ≫ 𝟙 _)
        rw [Category.comp_id]
        exact ((mapHomologyFunctorIso i Φ).hom.naturality (s.ι.app j)).symm)

/-- Exact coefficients commute with the native image diagram of the original cocone. -/
def homologyImageCoefficientIso (s : Cocone F) (i : ι) :
    homologyImageDiagram ((Φ.mapHomologicalComplex c).mapCocone s) i ≅
      homologyImageDiagram s i ⋙ Φ := by
  exact (im (J ⥤ D)).mapIso (homologyImageCoefficientArrowIso Φ s i) ≪≫
    PreservesImage.iso ((Functor.whiskeringRight J C D).obj Φ) (homologyImageLeg s i)

/-- The coefficient comparison retains the original image inclusion and point comparison. -/
@[reassoc]
theorem homologyImageCoefficientIso_hom_inclusion (s : Cocone F) (i : ι) :
    (homologyImageCoefficientIso Φ s i).hom ≫
        Functor.whiskerRight (homologyImageInclusion s i) Φ =
      homologyImageInclusion ((Φ.mapHomologicalComplex c).mapCocone s) i ≫
        (((Functor.const J).map ((mapHomologyFunctorIso i Φ).hom.app s.pt)) ≫
          (Functor.constComp (s.pt.homology i) Φ).inv) := by
  change (image.map (homologyImageCoefficientArrowIso Φ s i).hom ≫
      (PreservesImage.iso ((Functor.whiskeringRight J C D).obj Φ)
        (homologyImageLeg s i)).hom) ≫
      ((Functor.whiskeringRight J C D).obj Φ).map (image.ι (homologyImageLeg s i)) =
    image.ι (homologyImageLeg ((Φ.mapHomologicalComplex c).mapCocone s) i) ≫
      (homologyImageCoefficientArrowIso Φ s i).hom.right
  rw [Category.assoc, PreservesImage.hom_comp_map_image_ι, image.map_ι]

/-- The coefficient comparison retains the original image projection. -/
@[reassoc]
theorem homologyImageCoefficientIso_projection (s : Cocone F) (i : ι) :
    homologyImageProjection ((Φ.mapHomologicalComplex c).mapCocone s) i ≫
        (homologyImageCoefficientIso Φ s i).hom =
      Functor.whiskerLeft F (mapHomologyFunctorIso i Φ).hom ≫
        Functor.whiskerRight (homologyImageProjection s i) Φ := by
  change factorThruImage
      (homologyImageLeg ((Φ.mapHomologicalComplex c).mapCocone s) i) ≫
      (image.map (homologyImageCoefficientArrowIso Φ s i).hom ≫
        (PreservesImage.iso ((Functor.whiskeringRight J C D).obj Φ)
          (homologyImageLeg s i)).hom) =
    (homologyImageCoefficientArrowIso Φ s i).hom.left ≫
      ((Functor.whiskeringRight J C D).obj Φ).map (factorThruImage (homologyImageLeg s i))
  rw [← Category.assoc, image.factor_map, Category.assoc,
    PreservesImage.factorThruImage_comp_hom]

/-- Every coefficient component reads the original homology target through its canonical Iso. -/
@[reassoc]
theorem homologyImageCoefficientIso_hom_inclusion_app
    (s : Cocone F) (i : ι) (j : J) :
    (homologyImageCoefficientIso Φ s i).hom.app j ≫
        Φ.map ((homologyImageInclusion s i).app j) =
      (homologyImageInclusion ((Φ.mapHomologicalComplex c).mapCocone s) i).app j ≫
        (mapHomologyFunctorIso i Φ).hom.app s.pt := by
  have h := NatTrans.congr_app (homologyImageCoefficientIso_hom_inclusion Φ s i) j
  change (homologyImageCoefficientIso Φ s i).hom.app j ≫
      Φ.map ((homologyImageInclusion s i).app j) =
    (homologyImageInclusion ((Φ.mapHomologicalComplex c).mapCocone s) i).app j ≫
      ((mapHomologyFunctorIso i Φ).hom.app s.pt ≫ 𝟙 _) at h
  simpa only [Category.comp_id] using h

/-- Before taking images, every component retains the original homology projection. -/
@[reassoc]
theorem homologyImageCoefficientIso_projection_app (s : Cocone F) (i : ι) (j : J) :
    (homologyImageProjection ((Φ.mapHomologicalComplex c).mapCocone s) i).app j ≫
        (homologyImageCoefficientIso Φ s i).hom.app j =
      (mapHomologyFunctorIso i Φ).hom.app (F.obj j) ≫
        Φ.map ((homologyImageProjection s i).app j) :=
  NatTrans.congr_app (homologyImageCoefficientIso_projection Φ s i) j

/-- Evaluation agrees with the native image map of the homology-comparison square. -/
@[reassoc]
theorem homologyImageCoefficientIso_pointwise (s : Cocone F) (i : ι) (j : J) :
    ((homologyImageCoefficientIso Φ s i).hom.app j ≫
        Φ.map (homologyImagePointwiseIso s i j).hom) ≫
        (PreservesImage.iso Φ (homologyMap (s.ι.app j) i)).inv =
      (homologyImagePointwiseIso ((Φ.mapHomologicalComplex c).mapCocone s) i j).hom ≫
        image.map (Arrow.homMk'
          (f := homologyMap ((Φ.mapHomologicalComplex c).map (s.ι.app j)) i)
          (g := Φ.map (homologyMap (s.ι.app j) i))
          ((mapHomologyFunctorIso i Φ).hom.app (F.obj j))
          ((mapHomologyFunctorIso i Φ).hom.app s.pt)
          (by exact ((mapHomologyFunctorIso i Φ).hom.naturality (s.ι.app j)).symm)) := by
  apply (cancel_mono (image.ι (Φ.map (homologyMap (s.ι.app j) i)))).1
  simp only [Category.assoc, PreservesImage.inv_comp_image_ι_map,
    image.map_ι, Arrow.homMk'_right]
  rw [← Φ.map_comp, homologyImagePointwiseIso_hom_ι,
    homologyImagePointwiseIso_hom_ι_assoc, homologyImageCoefficientIso_hom_inclusion_app]

/-- Applying coefficients to an cocone-compatibility equation preserves that equation. -/
theorem homologyImageCoefficient_compatible
    (s : Cocone F) (t : Cocone G) (η : F ⟶ G) (f : s.pt ⟶ t.pt)
    (h : ∀ j : J, η.app j ≫ t.ι.app j = s.ι.app j ≫ f) (j : J) :
    (Functor.whiskerRight η (Φ.mapHomologicalComplex c)).app j ≫
        ((Φ.mapHomologicalComplex c).mapCocone t).ι.app j =
      ((Φ.mapHomologicalComplex c).mapCocone s).ι.app j ≫
        (Φ.mapHomologicalComplex c).map f := by
  change (Φ.mapHomologicalComplex c).map (η.app j) ≫
      (Φ.mapHomologicalComplex c).map (t.ι.app j) =
    (Φ.mapHomologicalComplex c).map (s.ι.app j) ≫ (Φ.mapHomologicalComplex c).map f
  rw [← Functor.map_comp, ← Functor.map_comp, h j]

/-- Exact coefficient transport commutes with arbitrary compatible diagram and target maps. -/
@[reassoc]
theorem homologyImageCoefficientIso_map_naturality
    (s : Cocone F) (t : Cocone G) (η : F ⟶ G) (f : s.pt ⟶ t.pt)
    (h : ∀ j : J, η.app j ≫ t.ι.app j = s.ι.app j ≫ f) (i : ι) :
    homologyImageMap ((Φ.mapHomologicalComplex c).mapCocone s)
        ((Φ.mapHomologicalComplex c).mapCocone t)
        (Functor.whiskerRight η (Φ.mapHomologicalComplex c))
        ((Φ.mapHomologicalComplex c).map f)
        (fun j ↦ homologyImageCoefficient_compatible Φ s t η f h j) i ≫
        (homologyImageCoefficientIso Φ t i).hom =
      (homologyImageCoefficientIso Φ s i).hom ≫
        Functor.whiskerRight (homologyImageMap s t η f h i) Φ := by
  apply NatTrans.ext
  funext j
  let sΦ := (Φ.mapHomologicalComplex c).mapCocone s
  let tΦ := (Φ.mapHomologicalComplex c).mapCocone t
  let m := homologyImageMap s t η f h i
  let mΦ := homologyImageMap sΦ tΦ (Functor.whiskerRight η (Φ.mapHomologicalComplex c))
    ((Φ.mapHomologicalComplex c).map f)
    (fun j ↦ homologyImageCoefficient_compatible Φ s t η f h j) i
  change mΦ.app j ≫ (homologyImageCoefficientIso Φ t i).hom.app j =
    (homologyImageCoefficientIso Φ s i).hom.app j ≫ Φ.map (m.app j)
  apply (cancel_mono (Φ.map ((homologyImageInclusion t i).app j))).1
  have hf := (mapHomologyFunctorIso i Φ).hom.naturality f
  change homologyMap ((Φ.mapHomologicalComplex c).map f) i ≫
      (mapHomologyFunctorIso i Φ).hom.app t.pt =
    (mapHomologyFunctorIso i Φ).hom.app s.pt ≫ Φ.map (homologyMap f i) at hf
  calc
    (mΦ.app j ≫ (homologyImageCoefficientIso Φ t i).hom.app j) ≫
        Φ.map ((homologyImageInclusion t i).app j) =
        mΦ.app j ≫ ((homologyImageInclusion tΦ i).app j ≫
          (mapHomologyFunctorIso i Φ).hom.app t.pt) := by
      rw [Category.assoc, homologyImageCoefficientIso_hom_inclusion_app]
    _ = ((homologyImageInclusion sΦ i).app j ≫
        homologyMap ((Φ.mapHomologicalComplex c).map f) i) ≫
        (mapHomologyFunctorIso i Φ).hom.app t.pt := by
      rw [← Category.assoc, homologyImageMap_inclusion_app]
    _ = (homologyImageInclusion sΦ i).app j ≫
        ((mapHomologyFunctorIso i Φ).hom.app s.pt ≫ Φ.map (homologyMap f i)) := by
      rw [Category.assoc, hf]
    _ = ((homologyImageCoefficientIso Φ s i).hom.app j ≫
        Φ.map ((homologyImageInclusion s i).app j)) ≫ Φ.map (homologyMap f i) := by
      rw [← Category.assoc, homologyImageCoefficientIso_hom_inclusion_app]
    _ = (homologyImageCoefficientIso Φ s i).hom.app j ≫
        Φ.map (m.app j ≫ (homologyImageInclusion t i).app j) := by
      rw [Category.assoc, ← Φ.map_comp, homologyImageMap_inclusion_app]
    _ = ((homologyImageCoefficientIso Φ s i).hom.app j ≫ Φ.map (m.app j)) ≫
        Φ.map ((homologyImageInclusion t i).app j) := by
      rw [Φ.map_comp, Category.assoc]

end HomologicalComplex
