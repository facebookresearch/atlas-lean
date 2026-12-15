/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ResolutionProductTailImageTransport
public import MathlibExt.CategoryTheory.Filtration.FullStepExhaustive
public import MathlibExt.CategoryTheory.Filtration.GradedPieceFunctor
meta import Lean.Elab.Tactic.Omega

/-!
# The original product-tail images as a native filtered object

Apply the native image functor to the actual tail-homology diagram over
the chosen total homology. Its monic structure maps are the original image
inclusions, and its adjacent transitions are the existing image steps.
The native graded-piece functor therefore reads the original grade
cokernel, with the same quotient projection.

Negative resolution support gives a full step at zero and earns the
colimit of the actual filtration. Lower column support supplies a zero
upper endpoint in each total degree. Neither construction changes the
underlying total or supplies a spectral-page comparison.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open HomologicalComplex₂.ResolutionProductTailCommonBoundary

universe u v

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
    (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) [M.HasTotal (.down ℤ)]

/-- The actual tail homology and inclusion form a diagram over the same total homology. -/
def originalTailHomologyOverDiagram (n : ℤ) : ℤᵒᵖ ⥤ Over (M.dualResolutionTotal.homology n) where
  obj i := Over.mk (toTotal M i.unop n)
  map {i j} f := Over.homMk (homologyMap (M.dualResolutionTailDecreasingFunctor.map f) n)
    (by
      change homologyMap (M.dualResolutionTailDecreasingFunctor.map f) n ≫
        homologyMap (M.dualResolutionTailInclusion j.unop) n =
        homologyMap (M.dualResolutionTailInclusion i.unop) n
      rw [← homologyMap_comp]
      congr 1
      simpa only [Functor.const_map, Category.comp_id] using
        M.dualResolutionTailDecreasingInclusion.naturality f)
  map_id i := by
    apply Over.OverMorphism.ext
    change homologyMap (M.dualResolutionTailDecreasingFunctor.map (𝟙 i)) n = 𝟙 _
    rw [Functor.map_id, homologyMap_id]
  map_comp f g := by
    apply Over.OverMorphism.ext
    change homologyMap (M.dualResolutionTailDecreasingFunctor.map (f ≫ g)) n =
      homologyMap (M.dualResolutionTailDecreasingFunctor.map f) n ≫
        homologyMap (M.dualResolutionTailDecreasingFunctor.map g) n
    rw [Functor.map_comp, homologyMap_comp]

/-- The native image functor produces the actual original homology filtration. -/
def originalTailHomologyFiltration (n : ℤ) : Filtration (M.dualResolutionTotal.homology n) ℤᵒᵖ where
  toMonoOver := originalTailHomologyOverDiagram M n ⋙ MonoOver.image

/-- A native filtered object with the the same original total homology as its underlying object. -/
def originalTailHomologyFilteredObject (n : ℤ) : FilteredObject C ℤᵒᵖ where
  X := M.dualResolutionTotal.homology n
  filtration := originalTailHomologyFiltration M n

/-- Every native level is the existing original tail-homology image. -/
theorem originalTailHomologyFilteredObject_obj (p n : ℤ) :
    (originalTailHomologyFilteredObject M n).filtration.obj (op p) = imagePiece M p n := rfl

/-- Every native structure map is the original inclusion into total homology. -/
theorem originalTailHomologyFilteredObject_ι (p n : ℤ) :
    (originalTailHomologyFilteredObject M n).filtration.ι.app (op p) =
      image.ι (toTotal M p n) := rfl

/-- All actual index maps retain the original image inclusion. -/
@[reassoc]
theorem originalTailHomologyFilteredObject_map_ι (n : ℤ) {i j : ℤᵒᵖ} (f : i ⟶ j) :
    (originalTailHomologyFilteredObject M n).filtration.diagram.map f ≫
      image.ι (toTotal M j.unop n) = image.ι (toTotal M i.unop n) := by
  simpa only [Functor.const_map, Category.comp_id] using
    (originalTailHomologyFilteredObject M n).filtration.ι.naturality f

/-- The decreasing adjacent arrow at the original integer cutoff. -/
def originalTailFiltrationStep (p : ℤ) : op (p + 1) ⟶ op p :=
  (homOfLE (show p ≤ p + 1 by omega)).op

/-- Native adjacent transitions agree with the existing original image steps. -/
theorem originalTailHomologyFilteredObject_step (p n : ℤ) :
    (originalTailHomologyFilteredObject M n).filtration.diagram.map
        (originalTailFiltrationStep p) = imageStep M p n := by
  apply (cancel_mono (image.ι (toTotal M p n))).1
  rw [originalTailHomologyFilteredObject_map_ι, imageStep_ι]

/-- The existing native graded-piece functor reads the original grade cokernel. -/
def originalTailFilteredGradeIso (p n : ℤ) :
    FilteredObject.gradedPiece (originalTailFiltrationStep p)
        (originalTailHomologyFilteredObject M n) ≅ grade M p n :=
  cokernel.mapIso (imageStep M p n) (Iso.refl _) (Iso.refl _)
    (by simpa only [Iso.refl_hom, Category.comp_id, Category.id_comp] using
      originalTailHomologyFilteredObject_step M p n)

/-- The native-to-original grade comparison preserves the original quotient projection. -/
@[reassoc]
theorem originalTailFilteredGradeIso_π (p n : ℤ) :
    cokernel.π ((originalTailHomologyFilteredObject M n).filtration.diagram.map
        (originalTailFiltrationStep p)) ≫ (originalTailFilteredGradeIso M p n).hom =
      cokernel.π (imageStep M p n) := by
  dsimp only [originalTailFilteredGradeIso, cokernel.mapIso, cokernel.map, Iso.refl_hom]
  rw [cokernel.π_desc, Category.id_comp]

section Exhaustion

variable (hneg : ∀ i r : ℤ, r < 0 → IsZero ((M.X i).X r))

include hneg in
/-- Negative resolution support makes the actual cutoff-zero structure map invertible. -/
theorem originalTailHomologyFilteredObject_zero_isIso (n : ℤ) :
    IsIso ((originalTailHomologyFilteredObject M n).filtration.ι.app (op 0)) := by
  change IsIso (originalTailZeroImageIso M hneg n).hom
  infer_instance

/-- The original native image filtration exhausts the same total homology by its actual cocone. -/
def originalTailHomologyFilteredObjectCoconeIsColimit (n : ℤ) :
    IsColimit (Filtration.fullStepCocone (originalTailHomologyFilteredObject M n).filtration) := by
  letI := originalTailHomologyFilteredObject_zero_isIso M hneg n
  exact Filtration.fullStepCoconeIsColimit (originalTailHomologyFilteredObject M n).filtration

/-- At each nonpositive cutoff, the actual inclusion is an isomorphism. -/
def originalTailHomologyFilteredObjectLowerIso (p n : ℤ) (hp : p ≤ 0) :
    (originalTailHomologyFilteredObject M n).filtration.obj (op p) ≅
      M.dualResolutionTotal.homology n := by
  letI := originalTailHomologyFilteredObject_zero_isIso M hneg n
  exact Filtration.fullStepLowerIso (originalTailHomologyFilteredObject M n).filtration (op p) hp

include hneg in
/-- Actual negative resolution support makes all negative native grades zero. -/
theorem originalTailFilteredGrade_lower_isZero (p n : ℤ) (hp : p < 0) :
    IsZero (FilteredObject.gradedPiece (originalTailFiltrationStep p)
      (originalTailHomologyFilteredObject M n)) := by
  let F := (originalTailHomologyFilteredObject M n).filtration
  letI : IsIso (F.ι.app (op (p + 1))) := by
    change IsIso (originalTailHomologyFilteredObjectLowerIso M hneg (p + 1) n (by omega)).hom
    infer_instance
  letI : IsIso (F.ι.app (op p)) := by
    change IsIso (originalTailHomologyFilteredObjectLowerIso M hneg p n (by omega)).hom
    infer_instance
  have hmap : F.diagram.map (originalTailFiltrationStep p) =
      F.ι.app (op (p + 1)) ≫ inv (F.ι.app (op p)) := by
    apply (cancel_mono (F.ι.app (op p))).1
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    simpa only [Functor.const_map, Category.comp_id] using
      F.ι.naturality (originalTailFiltrationStep p)
  letI : IsIso (F.diagram.map (originalTailFiltrationStep p)) := by
    rw [hmap]
    infer_instance
  exact isZero_cokernel_of_epi (F.diagram.map (originalTailFiltrationStep p))

end Exhaustion

section FiniteUpperEndpoint

variable [HasCountableProducts C] [LocallySmall.{v} C] [WellPowered.{v} C]
    [HasWidePullbacks.{v} C] [HasCoproducts.{v} C]
    (b : ℤ) (hbelow : ∀ i r : ℤ, i < b → IsZero ((M.X i).X r))

include hbelow

/-- Actual lower column support gives the zero upper levels of the native filtration. -/
theorem originalTailHomologyFilteredObject_upper_isZero (p n : ℤ) (hp : n - b < p) :
    IsZero ((originalTailHomologyFilteredObject M n).filtration.obj (op p)) :=
  productTotalOriginalImage_isZero_of_lower_columns M b hbelow p n hp

/-- Every native grade above the actual finite endpoint is zero. -/
theorem originalTailFilteredGrade_upper_isZero (p n : ℤ) (hp : n - b < p) :
    IsZero (FilteredObject.gradedPiece (originalTailFiltrationStep p)
      (originalTailHomologyFilteredObject M n)) :=
  IsZero.of_epi (cokernel.π ((originalTailHomologyFilteredObject M n).filtration.diagram.map
    (originalTailFiltrationStep p)))
    (originalTailHomologyFilteredObject_upper_isZero M b hbelow p n hp)

end FiniteUpperEndpoint

end HomologicalComplex₂
