/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.GradedObject
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
meta import Lean.Elab.Tactic.Omega

/-!
# Associated grades of decreasing integer diagrams

For a diagram G indexed by the opposite of the integers, its grade at p
is the cokernel of the actual transition from p + 1 to p. The construction
uses the native arrow cokernel functor and the category of graded objects.
Its projection retains the original diagram maps, and those projection
equations characterize every induced graded map.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory.Limits Opposite

universe u v

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasCokernels C]

/-- The adjacent arrow of the decreasing integer index category. -/
def integerAssociatedGradedStep (p : ℤ) : (op (p + 1) : ℤᵒᵖ) ⟶ op p :=
  Quiver.Hom.op (homOfLE (show p ≤ p + 1 by omega))

/-- Evaluation of an actual adjacent transition as an object of the arrow category. -/
def integerAssociatedGradedStepFunctor (p : ℤ) : (ℤᵒᵖ ⥤ C) ⥤ Arrow C where
  obj G := Arrow.mk (G.map (integerAssociatedGradedStep p))
  map η := Arrow.homMk (η.app (op (p + 1))) (η.app (op p))
    (η.naturality (integerAssociatedGradedStep p)).symm
  map_id G := by rfl
  map_comp η θ := by rfl

variable (C) in
/-- Adjacent cokernels, assembled by the native cokernel functor into a graded object. -/
def integerAssociatedGradedFunctor : (ℤᵒᵖ ⥤ C) ⥤ GradedObject ℤ C where
  obj G p := ((integerAssociatedGradedStepFunctor p) ⋙ coker (C := C)).obj G
  map η p := ((integerAssociatedGradedStepFunctor p) ⋙ coker (C := C)).map η
  map_id G := by
    funext p
    exact ((integerAssociatedGradedStepFunctor p) ⋙ coker (C := C)).map_id G
  map_comp η θ := by
    funext p
    exact ((integerAssociatedGradedStepFunctor p) ⋙ coker (C := C)).map_comp η θ

@[simp]
theorem integerAssociatedGradedFunctor_obj (G : ℤᵒᵖ ⥤ C) (p : ℤ) :
    (integerAssociatedGradedFunctor C).obj G p =
      cokernel (G.map (integerAssociatedGradedStep p)) := rfl

/-- The projection from the original p-th diagram object to its adjacent cokernel. -/
def integerAssociatedGradedProjection (G : ℤᵒᵖ ⥤ C) (p : ℤ) :
    G.obj (op p) ⟶ (integerAssociatedGradedFunctor C).obj G p :=
  cokernel.π (G.map (integerAssociatedGradedStep p))

instance integerAssociatedGradedProjection_epi (G : ℤᵒᵖ ⥤ C) (p : ℤ) :
    Epi (integerAssociatedGradedProjection G p) := by
  change Epi (cokernel.π (G.map (integerAssociatedGradedStep p)))
  infer_instance

@[reassoc]
theorem integerAssociatedGradedProjection_condition (G : ℤᵒᵖ ⥤ C) (p : ℤ) :
    G.map (integerAssociatedGradedStep p) ≫ integerAssociatedGradedProjection G p = 0 :=
  cokernel.condition _

/-- The graded map is the native cokernel map of the original naturality square. -/
theorem integerAssociatedGradedFunctor_map {G H : ℤᵒᵖ ⥤ C} (η : G ⟶ H) (p : ℤ) :
    (integerAssociatedGradedFunctor C).map η p =
      cokernel.map (G.map (integerAssociatedGradedStep p))
        (H.map (integerAssociatedGradedStep p)) (η.app (op (p + 1))) (η.app (op p))
        (η.naturality (integerAssociatedGradedStep p)) := rfl

/-- Induced graded maps retain the original projection before passing to the quotient. -/
@[reassoc]
theorem integerAssociatedGradedProjection_map {G H : ℤᵒᵖ ⥤ C} (η : G ⟶ H) (p : ℤ) :
    integerAssociatedGradedProjection G p ≫ (integerAssociatedGradedFunctor C).map η p =
      η.app (op p) ≫ integerAssociatedGradedProjection H p :=
  ((coker.π (C := C)).naturality ((integerAssociatedGradedStepFunctor p).map η)).symm

/-- The original projection equations uniquely determine the induced graded map. -/
theorem integerAssociatedGradedMap_unique {G H : ℤᵒᵖ ⥤ C} (η : G ⟶ H)
    (f : (integerAssociatedGradedFunctor C).obj G ⟶ (integerAssociatedGradedFunctor C).obj H)
    (h : ∀ p : ℤ, integerAssociatedGradedProjection G p ≫ f p =
      η.app (op p) ≫ integerAssociatedGradedProjection H p) :
    f = (integerAssociatedGradedFunctor C).map η := by
  funext p
  apply (cancel_epi (integerAssociatedGradedProjection G p)).1
  rw [integerAssociatedGradedProjection_map]
  exact h p

end CategoryTheory
