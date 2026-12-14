/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Images

/-!
# Homology images of a cocone of complexes

Apply the native homology functor to a cocone, then take the image of its
leg natural transformation in the abelian functor category. Its image
diagram embeds into the constant homology of the original cocone point.
Evaluation recovers the image of each original homology map. Every diagram
transition is mono, and compatible diagram and target chain maps induce
the native image maps with their original projection and inclusion laws.

The indexing category and complex shape are arbitrary. No colimit,
convergence, or homology of a colimit comparison is required.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe uC vC uJ vJ uI

namespace HomologicalComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]
    {J : Type uJ} [Category.{vJ} J] {ι : Type uI} {c : ComplexShape ι}
    {F G L : J ⥤ HomologicalComplex C c}

/-- The original cocone legs after applying the native homology functor. -/
def homologyImageLeg (s : Cocone F) (i : ι) :
    F ⋙ homologyFunctor C c i ⟶ (Functor.const J).obj (s.pt.homology i) :=
  ((homologyFunctor C c i).mapCocone s).ι

@[simp]
theorem homologyImageLeg_app (s : Cocone F) (i : ι) (j : J) :
    (homologyImageLeg s i).app j = homologyMap (s.ι.app j) i := rfl

/-- The native image of the homology-leg natural transformation. -/
def homologyImageDiagram (s : Cocone F) (i : ι) : J ⥤ C :=
  image (homologyImageLeg s i)

/-- The native image embedding into constant homology of the original point. -/
def homologyImageInclusion (s : Cocone F) (i : ι) :
    homologyImageDiagram s i ⟶ (Functor.const J).obj (s.pt.homology i) :=
  image.ι (homologyImageLeg s i)

instance homologyImageInclusion_mono (s : Cocone F) (i : ι) :
    Mono (homologyImageInclusion s i) := by
  change Mono (image.ι (homologyImageLeg s i))
  infer_instance

/-- The native factorization of the original homology diagram through its image. -/
def homologyImageProjection (s : Cocone F) (i : ι) :
    F ⋙ homologyFunctor C c i ⟶ homologyImageDiagram s i :=
  factorThruImage (homologyImageLeg s i)

@[reassoc]
theorem homologyImageProjection_inclusion (s : Cocone F) (i : ι) :
    homologyImageProjection s i ≫ homologyImageInclusion s i = homologyImageLeg s i :=
  image.fac _

@[reassoc]
theorem homologyImageProjection_inclusion_app (s : Cocone F) (i : ι) (j : J) :
    (homologyImageProjection s i).app j ≫ (homologyImageInclusion s i).app j =
      homologyMap (s.ι.app j) i :=
  NatTrans.congr_app (homologyImageProjection_inclusion s i) j

/-- Evaluation identifies the native diagram image with the original pointwise image. -/
def homologyImagePointwiseIso (s : Cocone F) (i : ι) (j : J) :
    (homologyImageDiagram s i).obj j ≅ image (homologyMap (s.ι.app j) i) :=
  (PreservesImage.iso ((evaluation J C).obj j) (homologyImageLeg s i)).symm

@[reassoc]
theorem homologyImagePointwiseIso_hom_ι (s : Cocone F) (i : ι) (j : J) :
    (homologyImagePointwiseIso s i j).hom ≫ image.ι (homologyMap (s.ι.app j) i) =
      (homologyImageInclusion s i).app j :=
  PreservesImage.inv_comp_image_ι_map ((evaluation J C).obj j) (homologyImageLeg s i)

@[reassoc]
theorem homologyImageProjection_pointwise (s : Cocone F) (i : ι) (j : J) :
    (homologyImageProjection s i).app j ≫ (homologyImagePointwiseIso s i j).hom =
      factorThruImage (homologyMap (s.ι.app j) i) := by
  apply (cancel_mono (image.ι (homologyMap (s.ι.app j) i))).1
  rw [Category.assoc, homologyImagePointwiseIso_hom_ι,
    homologyImageProjection_inclusion_app, image.fac]

/-- Each component of the natural image embedding is mono. -/
instance homologyImageInclusion_app_mono (s : Cocone F) (i : ι) (j : J) :
    Mono ((homologyImageInclusion s i).app j) :=
  (NatTrans.mono_iff_mono_app (homologyImageInclusion s i)).1 (inferInstance) j

/-- Transitions retain the original homology target. -/
@[reassoc]
theorem homologyImageDiagram_map_inclusion (s : Cocone F) (i : ι)
    {j k : J} (f : j ⟶ k) :
    (homologyImageDiagram s i).map f ≫ (homologyImageInclusion s i).app k =
      (homologyImageInclusion s i).app j := by
  have h := (homologyImageInclusion s i).naturality f
  change (homologyImageDiagram s i).map f ≫ (homologyImageInclusion s i).app k =
    (homologyImageInclusion s i).app j ≫ 𝟙 _ at h
  simpa only [Category.comp_id] using h

/-- Every transition is mono because it factors a monic original-target embedding. -/
instance homologyImageDiagram_map_mono (s : Cocone F) (i : ι)
    {j k : J} (f : j ⟶ k) : Mono ((homologyImageDiagram s i).map f) :=
  mono_of_mono_fac (homologyImageDiagram_map_inclusion s i f)

section CompatibleMaps

variable (s : Cocone F) (t : Cocone G) (η : F ⟶ G) (f : s.pt ⟶ t.pt)
    (h : ∀ j : J, η.app j ≫ t.ι.app j = s.ι.app j ≫ f)

/-- compatible chain maps give a square of original homology-leg transformations. -/
def homologyImageSquare (i : ι) :
    Arrow.mk (homologyImageLeg s i) ⟶ Arrow.mk (homologyImageLeg t i) :=
  Arrow.homMk (Functor.whiskerRight η (homologyFunctor C c i))
    ((Functor.const J).map (homologyMap f i)) (by
      apply NatTrans.ext
      funext j
      change homologyMap (η.app j) i ≫ homologyMap (t.ι.app j) i =
        homologyMap (s.ι.app j) i ≫ homologyMap f i
      rw [← homologyMap_comp, ← homologyMap_comp, h j])

/-- The native image map induced by the diagram and target chain maps. -/
def homologyImageMap (i : ι) :
    homologyImageDiagram s i ⟶ homologyImageDiagram t i :=
  image.map (homologyImageSquare s t η f h i)

/-- The induced map retains the original target homology map. -/
@[reassoc]
theorem homologyImageMap_inclusion (i : ι) :
    homologyImageMap s t η f h i ≫ homologyImageInclusion t i =
      homologyImageInclusion s i ≫ (Functor.const J).map (homologyMap f i) :=
  image.map_ι _

/-- The induced map retains the original diagram homology maps before taking images. -/
@[reassoc]
theorem homologyImageMap_projection (i : ι) :
    homologyImageProjection s i ≫ homologyImageMap s t η f h i =
      Functor.whiskerRight η (homologyFunctor C c i) ≫ homologyImageProjection t i :=
  image.factor_map _

@[reassoc]
theorem homologyImageMap_inclusion_app (i : ι) (j : J) :
    (homologyImageMap s t η f h i).app j ≫ (homologyImageInclusion t i).app j =
      (homologyImageInclusion s i).app j ≫ homologyMap f i :=
  NatTrans.congr_app (homologyImageMap_inclusion s t η f h i) j

@[reassoc]
theorem homologyImageMap_projection_app (i : ι) (j : J) :
    (homologyImageProjection s i).app j ≫ (homologyImageMap s t η f h i).app j =
      homologyMap (η.app j) i ≫ (homologyImageProjection t i).app j :=
  NatTrans.congr_app (homologyImageMap_projection s t η f h i) j

end CompatibleMaps

/-- Identity chain maps induce the identity on the original homology-image diagram. -/
theorem homologyImageMap_id (s : Cocone F) (i : ι) :
    homologyImageMap s s (𝟙 F) (𝟙 s.pt) (by intro j; simp) i = 𝟙 _ := by
  apply (cancel_mono (homologyImageInclusion s i)).1
  rw [homologyImageMap_inclusion, homologyMap_id, Functor.map_id,
    Category.comp_id, Category.id_comp]

/-- Composition of compatible chain maps induces composition of the native image maps. -/
theorem homologyImageMap_comp (s : Cocone F) (t : Cocone G) (u : Cocone L)
    (η : F ⟶ G) (θ : G ⟶ L) (f : s.pt ⟶ t.pt) (g : t.pt ⟶ u.pt)
    (h : ∀ j : J, η.app j ≫ t.ι.app j = s.ι.app j ≫ f)
    (k : ∀ j : J, θ.app j ≫ u.ι.app j = t.ι.app j ≫ g) (i : ι) :
    homologyImageMap s t η f h i ≫ homologyImageMap t u θ g k i =
      homologyImageMap s u (η ≫ θ) (f ≫ g) (by
        intro j
        change (η.app j ≫ θ.app j) ≫ u.ι.app j = s.ι.app j ≫ (f ≫ g)
        rw [Category.assoc, k j, ← Category.assoc, h j, Category.assoc]) i := by
  apply (cancel_mono (homologyImageInclusion u i)).1
  rw [Category.assoc, homologyImageMap_inclusion, ← Category.assoc,
    homologyImageMap_inclusion, Category.assoc, homologyImageMap_inclusion,
    homologyMap_comp, Functor.map_comp]

end HomologicalComplex
