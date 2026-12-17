/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.ModuleRoosElementCoordinates
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialRoosCokernelCoherence
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialRoosLimitComparison
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact

/-!
# Restriction of scalars preserves the original module Roos readers

The actual product comparison for restriction of scalars is bijective in
native module product coordinates. Ring and module universes are independent.
This earns preservation of the displayed product, rather than assuming it.
Native finite-limit/colimit preservation then gives Isos for the original
cokernel coefficient map and chosen-limit post map of every tower.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

universe uR uS v

namespace CategoryTheory.Limits.ModuleRoosRestriction

variable {R : Type uR} [Ring R] {S : Type uS} [Ring S]
    (f : R →+* S) (A : ℕᵒᵖ ⥤ ModuleCat.{v} S)

/-- The actual comparison retains the original carrier projection, despite changing scalars. -/
theorem productComparison_coordinate
    (a : (ModuleCat.restrictScalars.{v} f).obj (sequentialProduct A)) (m : ℕ) :
    (Pi.π (fun m : ℕ => (A ⋙ ModuleCat.restrictScalars.{v} f).obj (op m)) m).hom
        ((SequentialRoos.productComparison (ModuleCat.restrictScalars.{v} f) A).hom a) =
      (Pi.π (fun m : ℕ => A.obj (op m)) m).hom a := by
  have h := congrArg
    (fun g : (ModuleCat.restrictScalars.{v} f).obj (sequentialProduct A) ⟶
      (A ⋙ ModuleCat.restrictScalars.{v} f).obj (op m) => g.hom a)
    (SequentialRoos.productComparison_π (ModuleCat.restrictScalars.{v} f) A m)
  change (Pi.π (fun m : ℕ => (A ⋙ ModuleCat.restrictScalars.{v} f).obj (op m)) m).hom
      ((SequentialRoos.productComparison (ModuleCat.restrictScalars.{v} f) A).hom a) =
    (Pi.π (fun m : ℕ => A.obj (op m)) m).hom a at h
  exact h

/-- Original product coordinates earn injectivity of the canonical comparison. -/
theorem productComparison_injective :
    Function.Injective
      (SequentialRoos.productComparison (ModuleCat.restrictScalars.{v} f) A).hom := by
  intro a b hab
  apply moduleRoos_eq_of_coordinates A
  intro m
  have h := congrArg (fun x :
    (sequentialProduct (A ⋙ ModuleCat.restrictScalars.{v} f) : ModuleCat.{v} R) =>
    (Pi.π (fun m : ℕ => (A ⋙ (ModuleCat.restrictScalars.{v} f)).obj (op m)) m).hom x) hab
  simpa only [productComparison_coordinate] using h

/-- Native source/target product charts earn surjectivity without an assumed product Iso. -/
theorem productComparison_surjective :
    Function.Surjective
      (SequentialRoos.productComparison (ModuleCat.restrictScalars.{v} f) A).hom := by
  intro b
  let eS := ModuleCat.piIsoPi (fun m : ℕ => A.obj (op m))
  let eR := ModuleCat.piIsoPi (fun m : ℕ => (A ⋙ (ModuleCat.restrictScalars.{v} f)).obj (op m))
  let a : (sequentialProduct A : ModuleCat.{v} S) := eS.inv.hom (eR.hom.hom b)
  refine ⟨a, ?_⟩
  apply moduleRoos_eq_of_coordinates (A ⋙ (ModuleCat.restrictScalars.{v} f))
  intro m
  rw [productComparison_coordinate]
  change (Pi.π (fun m : ℕ => A.obj (op m)) m).hom
      (eS.inv.hom (eR.hom.hom b)) =
    (Pi.π (fun m : ℕ => (A ⋙ (ModuleCat.restrictScalars.{v} f)).obj (op m)) m).hom b
  rw [moduleRoos_product_inverse_coordinate, moduleRoos_product_coordinate]

/-- The original product comparison is an Iso with independent scalar/module universes. -/
theorem productComparison_isIso :
    IsIso (SequentialRoos.productComparison (ModuleCat.restrictScalars.{v} f) A) := by
  let e : (ModuleCat.restrictScalars.{v} f).obj (sequentialProduct A) ≅
      sequentialProduct (A ⋙ ModuleCat.restrictScalars.{v} f) :=
    (LinearEquiv.ofBijective
      (SequentialRoos.productComparison (ModuleCat.restrictScalars.{v} f) A).hom
      ⟨productComparison_injective f A, productComparison_surjective f A⟩).toModuleIso
  change IsIso e.hom
  infer_instance

/-- Preservation of just the displayed product follows from its actual native comparison. -/
theorem preservesDisplayedProduct :
    PreservesLimit (Discrete.functor (fun m : ℕ => A.obj (op m)))
      (ModuleCat.restrictScalars.{v} f) := by
  letI : IsIso (SequentialRoos.productComparison (ModuleCat.restrictScalars.{v} f) A) :=
    productComparison_isIso f A
  exact PreservesProduct.of_iso_comparison
    (ModuleCat.restrictScalars.{v} f) (fun m : ℕ => A.obj (op m))

/-- Native finite cokernel preservation gives the actual restriction-of-scalars cokernel Iso. -/
theorem cokernelComparison_isIso :
    IsIso (SequentialRoos.cokernelComparison (ModuleCat.restrictScalars.{v} f) A) := by
  letI := preservesDisplayedProduct f A
  exact SequentialRoos.cokernelComparison_isIso_of_preserved_product
    (ModuleCat.restrictScalars.{v} f) A

/-- Native finite kernel preservation gives the original chosen-limit map Iso. -/
theorem limitPost_isIso : IsIso (limit.post A (ModuleCat.restrictScalars.{v} f)) := by
  letI := preservesDisplayedProduct f A
  exact SequentialRoos.limitPost_isIso_of_preserved_roos_product_kernel
    (ModuleCat.restrictScalars.{v} f) A

/-- The cokernel Iso retains the image of the original quotient projection. -/
@[reassoc]
theorem cokernelComparison_π :
    (ModuleCat.restrictScalars.{v} f).map (sequentialLimOneπ A) ≫
        SequentialRoos.cokernelComparison (ModuleCat.restrictScalars.{v} f) A =
      (SequentialRoos.productComparison (ModuleCat.restrictScalars.{v} f) A) ≫
        sequentialLimOneπ (A ⋙ ModuleCat.restrictScalars.{v} f) :=
  SequentialRoos.cokernelComparison_π (ModuleCat.restrictScalars.{v} f) A

/-- The actual chosen-limit comparison retains the original full product inclusion. -/
@[reassoc]
theorem limitPost_toProduct :
    limit.post A (ModuleCat.restrictScalars.{v} f) ≫
        sequentialLimitToProduct (A ⋙ ModuleCat.restrictScalars.{v} f) =
      (ModuleCat.restrictScalars.{v} f).map (sequentialLimitToProduct A) ≫
        SequentialRoos.productComparison (ModuleCat.restrictScalars.{v} f) A :=
  SequentialRoos.limitPost_toProduct (ModuleCat.restrictScalars.{v} f) A

end CategoryTheory.Limits.ModuleRoosRestriction
