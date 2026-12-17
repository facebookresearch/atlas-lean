/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Filtration.Basic
public import MathlibExt.CategoryTheory.Filtration.GradedPieceFunctor
public import MathlibExt.Algebra.Homology.SpectralObject.StableIntervalGraded

/-!
# Image filtration of a full spectral interval

For a spectral object on a bounded preorder, the maps from bottom-to-cut
intervals into the full interval give a filtration of the full-interval
cohomology object. Its bottom is zero and its top is full. Stable spectral
intervals are the grades of this concrete image filtration, through the
existing image-cokernel comparison.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

universe u v w

namespace CategoryTheory.Abelian.SpectralObject

variable {C : Type u} [Category.{v} C] [Abelian C]
  {I : Type w} [Preorder I] [OrderBot I] [OrderTop I]
  (Y : SpectralObject C I)

/-- **Image filtration of the full interval.** Let $Y$ be a spectral object in an abelian
category, indexed by a preorder with bottom and top. For $n\in\mathbb Z$, filter
$H_Y^n(\bot,\top)$ by the images of $H_Y^n(\bot,i)\to H_Y^n(\bot,\top)$.

Source: derived here. -/
def abutmentImageFilteredObject (n : ℤ) : FilteredObject C I where
  X := Y.stableIntervalAbutment n
  filtration.toMonoOver :=
    { obj i := MonoOver.mk (image.ι (Y.stableIntervalStepToAbutment n i))
      map f := MonoOver.homMk (Y.stableIntervalImageMap n (leOfHom f))
        (Y.stableIntervalImageMap_comp_ι n (leOfHom f))
      map_id _ := Subsingleton.elim _ _
      map_comp _ _ := Subsingleton.elim _ _ }

/-- **Filtration term.** The filtration at $i$ is the actual image of the bottom-to-cut
map into $H_Y^n(\bot,\top)$.

Source: derived here. -/
@[simp]
theorem abutmentImageFilteredObject_obj (n : ℤ) (i : I) :
    (Y.abutmentImageFilteredObject n).filtration.obj i =
      image (Y.stableIntervalStepToAbutment n i) := rfl

/-- **Filtration inclusion.** The inclusion at $i$ is the image-factorization inclusion.

Source: derived here. -/
@[simp]
theorem abutmentImageFilteredObject_ι (n : ℤ) (i : I) :
    (Y.abutmentImageFilteredObject n).filtration.ι.app i =
      image.ι (Y.stableIntervalStepToAbutment n i) := rfl

/-- **Ordered image transition.** For $i\le j$, the filtration transition is the
canonical inclusion between the two abutment images.

Source: derived here. -/
@[simp]
theorem abutmentImageFilteredObject_map (n : ℤ) {i j : I} (h : i ≤ j) :
    (Y.abutmentImageFilteredObject n).filtration.diagram.map (homOfLE h) =
      Y.stableIntervalImageMap n h := rfl

/-- **Stable interval as a filtration grade.** For $i\le j$, the stable interval
$E_Y^n(\bot,i,j,\top)$ is the cokernel of the actual transition between the two
image-filtration terms.

Source: derived here. -/
def stableIntervalFiltrationGradeIso (n : ℤ) {i j : I} (h : i ≤ j) :
    Y.stableIntervalObj n h ≅
      FilteredObject.gradedPiece (homOfLE h) (Y.abutmentImageFilteredObject n) :=
  Y.stableIntervalImageCokernelIso n h

/-- **Grade projection formula.** The descended stable quotient followed by the grade
comparison is the cokernel projection of the ordered image transition.

Source: derived here. -/
@[reassoc]
theorem stableIntervalFiltrationGradeIso_π (n : ℤ) {i j : I} (h : i ≤ j) :
    Y.stableIntervalImageToStable n h ≫ (Y.stableIntervalFiltrationGradeIso n h).hom =
      cokernel.π ((Y.abutmentImageFilteredObject n).filtration.diagram.map (homOfLE h)) :=
  Y.stableIntervalImageToStable_comp_iso_hom n h

/-- **Zero bottom term.** The bottom image is zero, because the spectral value of the
identity interval $\bot\to\bot$ is zero.

Source: derived here. -/
theorem abutmentImageFilteredObject_bottom_isZero (n : ℤ) :
    IsZero ((Y.abutmentImageFilteredObject n).filtration.obj (⊥ : I)) := by
  have h : IsZero (Y.stableIntervalStep n (⊥ : I)) := by
    change IsZero ((Y.H n).obj (mk₁ (𝟙 (⊥ : I))))
    exact Y.isZero_H_map_mk₁_of_isIso n (𝟙 (⊥ : I))
  exact IsZero.of_epi (Y.stableIntervalStepToImage n (⊥ : I)) h

/-- **Full top-interval map.** The bottom-to-top step map at the top cut is the identity
of the full interval object.

Source: derived here. -/
theorem stableIntervalStepToAbutment_top (n : ℤ) :
    Y.stableIntervalStepToAbutment n (⊤ : I) =
      𝟙 (Y.stableIntervalAbutment n) := by
  dsimp only [stableIntervalStepToAbutment, stableIntervalAbutment,
    stableIntervalStep, stableIntervalLeftMiddle, stableIntervalFull]
  rw [show homMk₁ (𝟙 (⊥ : I)) (stableIntervalRight (⊤ : I)) (by subsingleton) =
      𝟙 (mk₁ (stableIntervalFull : (⊥ : I) ⟶ (⊤ : I))) from Subsingleton.elim _ _]
  exact (Y.H n).map_id _

/-- **Full top filtration term.** The image inclusion at the top cut is an isomorphism
onto $H_Y^n(\bot,\top)$.

Source: derived here. -/
instance abutmentImageFilteredObject_top_isIso (n : ℤ) :
    IsIso ((Y.abutmentImageFilteredObject n).filtration.ι.app (⊤ : I)) := by
  change IsIso (image.ι (Y.stableIntervalStepToAbutment n (⊤ : I)))
  letI : Epi (Y.stableIntervalStepToAbutment n (⊤ : I)) := by
    rw [Y.stableIntervalStepToAbutment_top]
    infer_instance
  letI : Epi (image.ι (Y.stableIntervalStepToAbutment n (⊤ : I))) :=
    epi_of_epi_fac (image.fac (Y.stableIntervalStepToAbutment n (⊤ : I)))
  exact isIso_of_mono_of_epi _

end CategoryTheory.Abelian.SpectralObject
