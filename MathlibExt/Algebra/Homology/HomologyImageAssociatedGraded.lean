/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomologyImageCocone
public import MathlibExt.CategoryTheory.IntegerAssociatedGradedTranslation

/-!
# Associated grades of original homology-image cocones

For an integer-indexed cocone of complexes, take the adjacent cokernels of
its native homology-image diagram. The original pointwise image coordinates
identify these grades with cokernels of the actual adjacent image maps.
Every comparison preserves the quotient projection. Compatible diagram
and target chain maps induce graded maps with identity and composition laws.

These are computed adjacent quotients on the unchanged cocone target; no
spectral-sequence grade identification or convergence conclusion is asserted.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
    {ι : Type w} {c : ComplexShape ι}
    {F G L : ℤᵒᵖ ⥤ HomologicalComplex C c}

/-- The associated graded object of the native original homology-image diagram. -/
def homologyImageAssociatedGraded (s : Cocone F) (i : ι) : GradedObject ℤ C :=
  (integerAssociatedGradedFunctor C).obj (homologyImageDiagram s i)

/-- The quotient projection from the actual p-th image diagram object. -/
def homologyImageAssociatedGradedProjection (s : Cocone F) (i : ι) (p : ℤ) :
    (homologyImageDiagram s i).obj (op p) ⟶ homologyImageAssociatedGraded s i p :=
  integerAssociatedGradedProjection (homologyImageDiagram s i) p

instance homologyImageAssociatedGradedProjection_epi (s : Cocone F) (i : ι) (p : ℤ) :
    Epi (homologyImageAssociatedGradedProjection s i p) := by
  change Epi (integerAssociatedGradedProjection (homologyImageDiagram s i) p)
  infer_instance

@[reassoc]
theorem homologyImageAssociatedGradedProjection_condition (s : Cocone F) (i : ι) (p : ℤ) :
    (homologyImageDiagram s i).map (integerAssociatedGradedStep p) ≫
      homologyImageAssociatedGradedProjection s i p = 0 :=
  integerAssociatedGradedProjection_condition (homologyImageDiagram s i) p

/-- The existing image transition expressed in its original pointwise image coordinates. -/
def homologyImagePointwiseStep (s : Cocone F) (i : ι) (p : ℤ) :
    image (homologyMap (s.ι.app (op (p + 1))) i) ⟶
      image (homologyMap (s.ι.app (op p)) i) :=
  (homologyImagePointwiseIso s i (op (p + 1))).inv ≫
    (homologyImageDiagram s i).map (integerAssociatedGradedStep p) ≫
      (homologyImagePointwiseIso s i (op p)).hom

instance homologyImagePointwiseStep_mono (s : Cocone F) (i : ι) (p : ℤ) :
    Mono (homologyImagePointwiseStep s i p) := by
  dsimp only [homologyImagePointwiseStep]
  infer_instance

/-- The pointwise transition embeds into the same original target homology. -/
@[reassoc]
theorem homologyImagePointwiseStep_ι (s : Cocone F) (i : ι) (p : ℤ) :
    homologyImagePointwiseStep s i p ≫ image.ι (homologyMap (s.ι.app (op p)) i) =
      image.ι (homologyMap (s.ι.app (op (p + 1))) i) := by
  calc
    homologyImagePointwiseStep s i p ≫ image.ι (homologyMap (s.ι.app (op p)) i) =
        (homologyImagePointwiseIso s i (op (p + 1))).inv ≫
          (homologyImageInclusion s i).app (op (p + 1)) := by
      simp only [homologyImagePointwiseStep, Category.assoc,
        homologyImagePointwiseIso_hom_ι, homologyImageDiagram_map_inclusion]
    _ = image.ι (homologyMap (s.ι.app (op (p + 1))) i) := by
      rw [← homologyImagePointwiseIso_hom_ι s i (op (p + 1)), Iso.inv_hom_id_assoc]

/-- The native pointwise image Isos identify the actual adjacent arrows. -/
def homologyImagePointwiseStepIso (s : Cocone F) (i : ι) (p : ℤ) :
    Arrow.mk ((homologyImageDiagram s i).map (integerAssociatedGradedStep p)) ≅
      Arrow.mk (homologyImagePointwiseStep s i p) :=
  Arrow.isoMk (homologyImagePointwiseIso s i (op (p + 1)))
    (homologyImagePointwiseIso s i (op p)) (by
      dsimp only [homologyImagePointwiseStep]
      rw [Iso.hom_inv_id_assoc])

/-- The computed grade is the cokernel of the original pointwise image transition. -/
def homologyImageAssociatedGradedPointwiseIso (s : Cocone F) (i : ι) (p : ℤ) :
    homologyImageAssociatedGraded s i p ≅ cokernel (homologyImagePointwiseStep s i p) :=
  (coker (C := C)).mapIso (homologyImagePointwiseStepIso s i p)

/-- The grade chart retains the original image-coordinate quotient projection. -/
@[reassoc]
theorem homologyImageAssociatedGradedPointwise_projection (s : Cocone F) (i : ι) (p : ℤ) :
    homologyImageAssociatedGradedProjection s i p ≫
        (homologyImageAssociatedGradedPointwiseIso s i p).hom =
      (homologyImagePointwiseIso s i (op p)).hom ≫
        cokernel.π (homologyImagePointwiseStep s i p) :=
  ((coker.π (C := C)).naturality (homologyImagePointwiseStepIso s i p).hom).symm

section CompatibleMaps

variable (s : Cocone F) (t : Cocone G) (η : F ⟶ G) (f : s.pt ⟶ t.pt)
    (h : ∀ j : ℤᵒᵖ, η.app j ≫ t.ι.app j = s.ι.app j ≫ f)

/-- The graded map induced by the actual compatible original chain maps. -/
def homologyImageAssociatedGradedMap (i : ι) :
    homologyImageAssociatedGraded s i ⟶ homologyImageAssociatedGraded t i :=
  (integerAssociatedGradedFunctor C).map (homologyImageMap s t η f h i)

/-- The induced map retains the actual image map before passing to its adjacent quotient. -/
@[reassoc]
theorem homologyImageAssociatedGradedMap_projection (i : ι) (p : ℤ) :
    homologyImageAssociatedGradedProjection s i p ≫
        homologyImageAssociatedGradedMap s t η f h i p =
      (homologyImageMap s t η f h i).app (op p) ≫
        homologyImageAssociatedGradedProjection t i p :=
  integerAssociatedGradedProjection_map (homologyImageMap s t η f h i) p

end CompatibleMaps

/-- Identity chain maps induce the identity of the computed graded object. -/
theorem homologyImageAssociatedGradedMap_id (s : Cocone F) (i : ι) :
    homologyImageAssociatedGradedMap s s (𝟙 F) (𝟙 s.pt) (by intro j; simp) i = 𝟙 _ := by
  dsimp only [homologyImageAssociatedGradedMap]
  rw [homologyImageMap_id, Functor.map_id]

/-- Composition retains the same actual chain maps in every adjacent grade. -/
theorem homologyImageAssociatedGradedMap_comp (s : Cocone F) (t : Cocone G) (u : Cocone L)
    (η : F ⟶ G) (θ : G ⟶ L) (f : s.pt ⟶ t.pt) (g : t.pt ⟶ u.pt)
    (h : ∀ j : ℤᵒᵖ, η.app j ≫ t.ι.app j = s.ι.app j ≫ f)
    (k : ∀ j : ℤᵒᵖ, θ.app j ≫ u.ι.app j = t.ι.app j ≫ g) (i : ι) :
    homologyImageAssociatedGradedMap s t η f h i ≫
        homologyImageAssociatedGradedMap t u θ g k i =
      homologyImageAssociatedGradedMap s u (η ≫ θ) (f ≫ g) (by
        intro j
        change (η.app j ≫ θ.app j) ≫ u.ι.app j = s.ι.app j ≫ (f ≫ g)
        rw [Category.assoc, k j, ← Category.assoc, h j, Category.assoc]) i := by
  dsimp only [homologyImageAssociatedGradedMap]
  rw [← Functor.map_comp, homologyImageMap_comp]

end HomologicalComplex
