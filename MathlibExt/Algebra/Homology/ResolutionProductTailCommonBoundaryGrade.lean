/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ResolutionProductTailCommonBoundary
public import MathlibExt.CategoryTheory.Abelian.DiagramLemmas.KernelBoundaryImageQuotient

/-!
# The common-boundary quotient and the homology-image grade of resolution tails

Let K be an integer bicomplex in Dᵒᵖ with a chosen total, and write Tₚ for its
resolution-product tails and C for its dual-resolution total. The two native
homology sequences give u:Hⁿ(Tₚ)→kernel δ and the prefix boundary
x:Hⁿ⁻¹(C/Tₚ)→Hⁿ(Tₚ). The quotient cokernel(x≫u) is canonically
image(Hⁿ(Tₚ)→Hⁿ(C)) / image(Hⁿ(Tₚ₊₁)→Hⁿ(C)).

The isomorphism retains the projection from tail homology. The existing map
from the homology-image grade to the common-boundary quotient is its inverse.
The integer n is the total degree; no boundedness or limit-continuity condition
is used.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace HomologicalComplex₂.ResolutionProductTailCommonBoundary

variable {D : Type u} [Category.{v} D] [Abelian D]
  (K : HomologicalComplex₂ Dᵒᵖ (.down ℤ) (.down ℤ)) [K.HasTotal (.down ℤ)]

private theorem layerMaps_zero (p n : ℤ) :
    homologyMap (K.dualResolutionTailMap p (p + 1) (by omega)) n ≫
      homologyMap (cokernel.π (K.dualResolutionTailMap p (p + 1) (by omega))) n = 0 := by
  rw [← homologyMap_comp, cokernel.condition, homologyMap_zero]

private theorem layerProjection_connecting_zero (p n : ℤ) :
    homologyMap (cokernel.π (K.dualResolutionTailMap p (p + 1) (by omega))) n ≫
      connecting K p n = 0 :=
  (layerSequence_shortExact K p).comp_δ n (n + 1) (by rfl)

private theorem layerMaps_exact (p n : ℤ) :
    (ShortComplex.mk
      (homologyMap (K.dualResolutionTailMap p (p + 1) (by omega)) n)
      (homologyMap (cokernel.π (K.dualResolutionTailMap p (p + 1) (by omega))) n)
      (by exact layerMaps_zero K p n)).Exact :=
  (layerSequence_shortExact K p).homology_exact₂ n

private theorem layerProjection_connecting_exact (p n : ℤ) :
    (ShortComplex.mk
      (homologyMap (cokernel.π (K.dualResolutionTailMap p (p + 1) (by omega))) n)
      (connecting K p n) (by exact layerProjection_connecting_zero K p n)).Exact :=
  (layerSequence_shortExact K p).homology_exact₃ n (n + 1) (by rfl)

private theorem prefixBoundary_toTotal_zero (p n : ℤ) :
    prefixBoundary K p n ≫ toTotal K p n = 0 :=
  (prefixSequence_shortExact K p).δ_comp (n - 1) n (by omega)

private theorem prefixBoundary_toTotal_exact (p n : ℤ) :
    (ShortComplex.mk (prefixBoundary K p n) (toTotal K p n)
      (by exact prefixBoundary_toTotal_zero K p n)).Exact :=
  (prefixSequence_shortExact K p).homology_exact₁ (n - 1) n (by omega)

/-- The common-boundary quotient as the quotient of the two composite images. -/
def compositeImageIso (p n : ℤ) : cyclesQuotient K p n ≅
    cokernel (imageCompMap
      (homologyMap (K.dualResolutionTailMap p (p + 1) (by omega)) n) (toTotal K p n)) :=
  CategoryTheory.KernelBoundaryImageQuotient.imageIso
    (homologyMap (K.dualResolutionTailMap p (p + 1) (by omega)) n)
    (homologyMap (cokernel.π (K.dualResolutionTailMap p (p + 1) (by omega))) n)
    (connecting K p n) (by exact layerMaps_zero K p n)
    (by exact layerProjection_connecting_zero K p n) (prefixBoundary K p n)
    (by exact layerMaps_exact K p n) (by exact layerProjection_connecting_exact K p n)
    (toTotal K p n) (by exact prefixBoundary_toTotal_zero K p n)
    (by exact prefixBoundary_toTotal_exact K p n)

@[reassoc]
theorem cycleProjection_compositeImageIso_hom (p n : ℤ) :
    cycleProjection K p n ≫ cokernel.π (incomingBoundary K p n) ≫
        (compositeImageIso K p n).hom =
      factorThruImage (toTotal K p n) ≫ cokernel.π (imageCompMap
        (homologyMap (K.dualResolutionTailMap p (p + 1) (by omega)) n) (toTotal K p n)) := by
  unfold compositeImageIso
  simpa only [CategoryTheory.KernelBoundaryImageQuotient.projection,
    CategoryTheory.KernelBoundaryImageQuotient.cycleProjection,
    cycleProjection, incomingBoundary, Category.assoc] using
    CategoryTheory.KernelBoundaryImageQuotient.projection_imageIso_hom
      (homologyMap (K.dualResolutionTailMap p (p + 1) (by omega)) n)
      (homologyMap (cokernel.π (K.dualResolutionTailMap p (p + 1) (by omega))) n)
      (connecting K p n) (by exact layerMaps_zero K p n)
      (by exact layerProjection_connecting_zero K p n) (prefixBoundary K p n)
      (by exact layerMaps_exact K p n) (by exact layerProjection_connecting_exact K p n)
      (toTotal K p n) (by exact prefixBoundary_toTotal_zero K p n)
      (by exact prefixBoundary_toTotal_exact K p n)

/-- Transport the composite image to the preceding tail image. -/
def imagesCokernelIso (p n : ℤ) :
    cokernel (imageCompMap
      (homologyMap (K.dualResolutionTailMap p (p + 1) (by omega)) n) (toTotal K p n)) ≅
        grade K p n :=
  cokernel.mapIso
    (imageCompMap
      (homologyMap (K.dualResolutionTailMap p (p + 1) (by omega)) n) (toTotal K p n))
    (imageStep K p n) (image.eqToIso (tailMap_toTotal K p n)) (Iso.refl _) (by
      apply (cancel_mono (image.ι (toTotal K p n))).1
      simp only [Iso.refl_hom, Category.comp_id, Category.assoc,
        imageCompMap_ι, imageStep_ι]
      exact image.eq_fac (tailMap_toTotal K p n))

@[reassoc (attr := simp)]
theorem imagesCokernelIso_π_hom (p n : ℤ) :
    cokernel.π (imageCompMap
      (homologyMap (K.dualResolutionTailMap p (p + 1) (by omega)) n) (toTotal K p n)) ≫
        (imagesCokernelIso K p n).hom = cokernel.π (imageStep K p n) := by
  simp only [imagesCokernelIso, cokernel.mapIso, cokernel.map,
    cokernel.π_desc, Iso.refl_hom, Category.id_comp]

/-- The common-boundary quotient computes the grade in the total homology. -/
def cyclesQuotientGradeIso (p n : ℤ) : cyclesQuotient K p n ≅ grade K p n :=
  compositeImageIso K p n ≪≫ imagesCokernelIso K p n

@[reassoc]
theorem cycleProjection_gradeIso_hom (p n : ℤ) :
    cycleProjection K p n ≫ cokernel.π (incomingBoundary K p n) ≫
        (cyclesQuotientGradeIso K p n).hom =
      factorThruImage (toTotal K p n) ≫ cokernel.π (imageStep K p n) := by
  rw [cyclesQuotientGradeIso, Iso.trans_hom,
    cycleProjection_compositeImageIso_hom_assoc, imagesCokernelIso_π_hom]

theorem gradeIso_hom_gradeToCyclesQuotient (p n : ℤ) :
    (cyclesQuotientGradeIso K p n).hom ≫ gradeToCyclesQuotient K p n =
      𝟙 (cyclesQuotient K p n) := by
  let q := cycleProjection K p n ≫ cokernel.π (incomingBoundary K p n)
  letI : Epi q := by dsimp only [q]; infer_instance
  apply (cancel_epi q).1
  simp only [Category.comp_id]
  calc
    q ≫ ((cyclesQuotientGradeIso K p n).hom ≫ gradeToCyclesQuotient K p n) =
        (cycleProjection K p n ≫ cokernel.π (incomingBoundary K p n) ≫
          (cyclesQuotientGradeIso K p n).hom) ≫ gradeToCyclesQuotient K p n := by
      simp only [q, Category.assoc]
    _ = (factorThruImage (toTotal K p n) ≫ cokernel.π (imageStep K p n)) ≫
        gradeToCyclesQuotient K p n :=
      congrArg (fun t => t ≫ gradeToCyclesQuotient K p n) (cycleProjection_gradeIso_hom K p n)
    _ = factorThruImage (toTotal K p n) ≫
        (cokernel.π (imageStep K p n) ≫ gradeToCyclesQuotient K p n) :=
      Category.assoc _ _ _
    _ = factorThruImage (toTotal K p n) ≫ imageToCyclesQuotient K p n :=
      congrArg (fun t => factorThruImage (toTotal K p n) ≫ t) (gradeToCyclesQuotient_π K p n)
    _ = cycleProjection K p n ≫ cokernel.π (incomingBoundary K p n) :=
      imageToCyclesQuotient_cover K p n
    _ = q := rfl

/-- The previously constructed grade map is the inverse of the quotient isomorphism. -/
theorem gradeToCyclesQuotient_eq_inv (p n : ℤ) :
    gradeToCyclesQuotient K p n = (cyclesQuotientGradeIso K p n).inv := by
  apply (cancel_epi (cyclesQuotientGradeIso K p n).hom).1
  exact (gradeIso_hom_gradeToCyclesQuotient K p n).trans
    (cyclesQuotientGradeIso K p n).hom_inv_id.symm

instance gradeToCyclesQuotient_isIso (p n : ℤ) : IsIso (gradeToCyclesQuotient K p n) := by
  rw [gradeToCyclesQuotient_eq_inv]
  infer_instance

@[reassoc]
theorem gradeToCyclesQuotient_gradeIso_hom (p n : ℤ) :
    gradeToCyclesQuotient K p n ≫ (cyclesQuotientGradeIso K p n).hom = 𝟙 (grade K p n) := by
  rw [gradeToCyclesQuotient_eq_inv, Iso.inv_hom_id]

end HomologicalComplex₂.ResolutionProductTailCommonBoundary
