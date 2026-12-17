/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralObject.AbutmentImageNaturality
public import MathlibExt.Algebra.Homology.SpectralObject.ConnectingCyclesNaturality

/-!
# Coefficient maps of the ordered image grades

The existing filtered abutment map gives the square on two ordered
image terms. Its induced cokernel map is the coefficient map of their
grade, with the original image and quotient projection characteristics.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

namespace CategoryTheory.Abelian.SpectralObject

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C]
  {I : Type w} [Preorder I] [OrderBot I] [OrderTop I]
  {Y Z : SpectralObject C I}

/-- **Ordered image-transition square.** The cut maps of a
spectral-object morphism commute with the inclusion of two ordered
abutment images in the same degree.

Source: derived here. -/
@[reassoc]
theorem stableIntervalImageMap_coefficient_naturality
    (φ : Y ⟶ Z) (n : ℤ) {i j : I} (hij : i ≤ j) :
    Y.stableIntervalImageMap n hij ≫ abutmentImageCutMap φ n j =
      abutmentImageCutMap φ n i ≫ Z.stableIntervalImageMap n hij := by
  exact (abutmentImageFilteredMap φ n).natTrans.naturality (homOfLE hij)

/-- **Ordered image-grade coefficient map.** The map is induced on
the cokernel of the original transition between the two image terms.

Source: derived here. -/
def stableIntervalImageGradeMap
    (φ : Y ⟶ Z) (n : ℤ) {i j : I} (hij : i ≤ j) :
    cokernel (Y.stableIntervalImageMap n hij) ⟶
      cokernel (Z.stableIntervalImageMap n hij) :=
  cokernel.map (Y.stableIntervalImageMap n hij) (Z.stableIntervalImageMap n hij)
    (abutmentImageCutMap φ n i) (abutmentImageCutMap φ n j)
    (stableIntervalImageMap_coefficient_naturality φ n hij)

/-- **The image-grade projection square.** The upper cut map
followed by the target quotient projection is the original projection
followed by the induced grade map.

Source: derived here. -/
@[reassoc]
theorem stableIntervalImageGradeMap_π
    (φ : Y ⟶ Z) (n : ℤ) {i j : I} (hij : i ≤ j) :
    cokernel.π (Y.stableIntervalImageMap n hij) ≫ stableIntervalImageGradeMap φ n hij =
      abutmentImageCutMap φ n j ≫ cokernel.π (Z.stableIntervalImageMap n hij) := by
  simp only [stableIntervalImageGradeMap, cokernel.map, cokernel.π_desc]

/-- **Identity on an image grade.** The identity spectral-object map
induces the identity on the original ordered image quotient.

Source: derived here. -/
@[simp]
theorem stableIntervalImageGradeMap_id
    (Y : SpectralObject C I) (n : ℤ) {i j : I} (hij : i ≤ j) :
    stableIntervalImageGradeMap (𝟙 Y) n hij = 𝟙 _ := by
  apply (cancel_epi (cokernel.π (Y.stableIntervalImageMap n hij))).mp
  rw [stableIntervalImageGradeMap_π]
  have h := congrArg (fun f => f.natTrans.app j) (abutmentImageFilteredMap_id Y n)
  change abutmentImageCutMap (𝟙 Y) n j = 𝟙 _ at h
  rw [h]
  simp only [Category.id_comp, Category.comp_id]

/-- **Composition on an image grade.** The quotient maps retain
composition of the original spectral-object morphisms.

Source: derived here. -/
@[simp]
theorem stableIntervalImageGradeMap_comp {T : SpectralObject C I}
    (φ : Y ⟶ Z) (ψ : Z ⟶ T) (n : ℤ) {i j : I} (hij : i ≤ j) :
    stableIntervalImageGradeMap (φ ≫ ψ) n hij =
      stableIntervalImageGradeMap φ n hij ≫ stableIntervalImageGradeMap ψ n hij := by
  apply (cancel_epi (cokernel.π (Y.stableIntervalImageMap n hij))).mp
  have h := congrArg (fun f => f.natTrans.app j)
    (abutmentImageFilteredMap_comp φ ψ n)
  change abutmentImageCutMap (φ ≫ ψ) n j =
    abutmentImageCutMap φ n j ≫ abutmentImageCutMap ψ n j at h
  simp only [Category.assoc, stableIntervalImageGradeMap_π,
    stableIntervalImageGradeMap_π_assoc, h]

/-- **Image epimorphism coefficient square.** The canonical map from
the bottom-to-cut interval to its abutment image commutes with the
existing image cut map.

Source: derived here. -/
@[reassoc]
theorem stableIntervalStepToImage_coefficient_naturality
    (φ : Y ⟶ Z) (n : ℤ) (i : I) :
    Y.stableIntervalStepToImage n i ≫ abutmentImageCutMap φ n i =
      (φ.hom n).app (mk₁ (stableIntervalLeftMiddle i)) ≫
        Z.stableIntervalStepToImage n i := by
  apply (cancel_mono (image.ι (Z.stableIntervalStepToAbutment n i))).mp
  simp only [Category.assoc, abutmentImageCutMap_ι, abutmentImageFilteredObject_ι,
    stableIntervalStepToImage, image.fac]
  exact ((φ.hom n).naturality
    (homMk₁ (𝟙 (⊥ : I)) (stableIntervalRight i) (by subsingleton)))

/-- **Stable interval quotient coefficient square.** The original
epimorphism from the upper bottom-to-cut interval to the stable
four-cut spectral interval commutes with the same spectral-object map.

Source: derived here. -/
@[reassoc]
theorem stableIntervalStepToStable_coefficient_naturality
    (φ : Y ⟶ Z) (n : ℤ) {i j : I} (hij : i ≤ j) :
    Y.stableIntervalStepToStable n hij ≫
        Hom.EMap φ (stableIntervalLeft i) (stableIntervalMiddle hij) (stableIntervalRight j)
          (n - 1) n (n + 1) (by omega) (by omega) =
      (φ.hom n).app (mk₁ (stableIntervalLeftMiddle j)) ≫
        Z.stableIntervalStepToStable n hij := by
  exact Hom.cokernelSequenceE_g_coefficient_naturality φ
    (stableIntervalLeft i) (stableIntervalMiddle hij) (stableIntervalRight j)
    (stableIntervalLeftMiddle j) (stableIntervalLeft_comp_middle hij)
    (n - 1) n (n + 1) (by omega) (by omega)

/-- **Descended stable quotient coefficient square.** The image
cut map commutes with the quotient from the upper image term to the
stable interval. The square is forced by the original interval-to-image
epimorphism and its factorization characteristic.

Source: derived here. -/
@[reassoc]
theorem stableIntervalImageToStable_coefficient_naturality
    (φ : Y ⟶ Z) (n : ℤ) {i j : I} (hij : i ≤ j) :
    abutmentImageCutMap φ n j ≫ Z.stableIntervalImageToStable n hij =
      Y.stableIntervalImageToStable n hij ≫
        Hom.EMap φ (stableIntervalLeft i) (stableIntervalMiddle hij) (stableIntervalRight j)
          (n - 1) n (n + 1) (by omega) (by omega) := by
  apply (cancel_epi (Y.stableIntervalStepToImage n j)).mp
  calc
    _ = (Y.stableIntervalStepToImage n j ≫ abutmentImageCutMap φ n j) ≫
        Z.stableIntervalImageToStable n hij := by simp only [Category.assoc]
    _ = ((φ.hom n).app (mk₁ (stableIntervalLeftMiddle j)) ≫
        Z.stableIntervalStepToImage n j) ≫ Z.stableIntervalImageToStable n hij := by
      rw [stableIntervalStepToImage_coefficient_naturality]
    _ = (φ.hom n).app (mk₁ (stableIntervalLeftMiddle j)) ≫
        Z.stableIntervalStepToStable n hij := by
      simp only [Category.assoc, stableIntervalStepToImage_comp_imageToStable]
    _ = Y.stableIntervalStepToStable n hij ≫
        Hom.EMap φ (stableIntervalLeft i) (stableIntervalMiddle hij) (stableIntervalRight j)
          (n - 1) n (n + 1) (by omega) (by omega) :=
      (stableIntervalStepToStable_coefficient_naturality φ n hij).symm
    _ = _ := by simp only [Category.assoc, stableIntervalStepToImage_comp_imageToStable]

/-- **Stable interval and ordered image-grade coefficient square.**
The existing comparison
\(E_Y^n(\bot,i,j,\top)\cong\operatorname{coker}(\operatorname{im}_i
\to\operatorname{im}_j)\) commutes with the original spectral
homology map and the induced quotient map of its image filtration.

Source: derived here. -/
@[reassoc]
theorem stableIntervalImageCokernelIso_coefficient_naturality
    (φ : Y ⟶ Z) (n : ℤ) {i j : I} (hij : i ≤ j) :
    Hom.EMap φ (stableIntervalLeft i) (stableIntervalMiddle hij) (stableIntervalRight j)
        (n - 1) n (n + 1) (by omega) (by omega) ≫
        (Z.stableIntervalImageCokernelIso n hij).hom =
      (Y.stableIntervalImageCokernelIso n hij).hom ≫ stableIntervalImageGradeMap φ n hij := by
  apply (cancel_epi (Y.stableIntervalImageToStable n hij)).mp
  calc
    _ = (Y.stableIntervalImageToStable n hij ≫
        Hom.EMap φ (stableIntervalLeft i) (stableIntervalMiddle hij) (stableIntervalRight j)
          (n - 1) n (n + 1) (by omega) (by omega)) ≫
        (Z.stableIntervalImageCokernelIso n hij).hom := by simp only [Category.assoc]
    _ = (abutmentImageCutMap φ n j ≫ Z.stableIntervalImageToStable n hij) ≫
        (Z.stableIntervalImageCokernelIso n hij).hom := by
      rw [← stableIntervalImageToStable_coefficient_naturality]
    _ = abutmentImageCutMap φ n j ≫ cokernel.π (Z.stableIntervalImageMap n hij) := by
      simp only [Category.assoc, stableIntervalImageToStable_comp_iso_hom]
    _ = cokernel.π (Y.stableIntervalImageMap n hij) ≫ stableIntervalImageGradeMap φ n hij :=
      (stableIntervalImageGradeMap_π φ n hij).symm
    _ = _ := by
      simp only [← Category.assoc, stableIntervalImageToStable_comp_iso_hom]

end CategoryTheory.Abelian.SpectralObject
