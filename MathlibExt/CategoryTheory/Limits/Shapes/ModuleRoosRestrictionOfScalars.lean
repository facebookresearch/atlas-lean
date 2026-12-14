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

local notation "H" => ModuleCat.restrictScalars.{v} f
local notation "P" => sequentialProduct A
local notation "Q" => sequentialProduct (A ⋙ H)
local notation "q" => SequentialRoos.productComparison H A

/-- The actual comparison retains the original carrier projection, despite changing scalars. -/
theorem productComparison_coordinate (a : H.obj P) (m : ℕ) :
    (Pi.π (fun m : ℕ => (A ⋙ H).obj (op m)) m).hom (q.hom a) =
      (Pi.π (fun m : ℕ => A.obj (op m)) m).hom a := by
  have h := congrArg
    (fun g : H.obj P ⟶ (A ⋙ H).obj (op m) => g.hom a)
    (SequentialRoos.productComparison_π H A m)
  change (Pi.π (fun m : ℕ => (A ⋙ H).obj (op m)) m).hom (q.hom a) =
    (Pi.π (fun m : ℕ => A.obj (op m)) m).hom a at h
  exact h

/-- Original product coordinates earn injectivity of the canonical comparison. -/
theorem productComparison_injective : Function.Injective q.hom := by
  intro a b hab
  apply moduleRoos_eq_of_coordinates A
  intro m
  have h := congrArg (fun x : Q =>
    (Pi.π (fun m : ℕ => (A ⋙ H).obj (op m)) m).hom x) hab
  simpa only [productComparison_coordinate] using h

/-- Native source/target product charts earn surjectivity without an assumed product Iso. -/
theorem productComparison_surjective : Function.Surjective q.hom := by
  intro b
  let eS := ModuleCat.piIsoPi (fun m : ℕ => A.obj (op m))
  let eR := ModuleCat.piIsoPi (fun m : ℕ => (A ⋙ H).obj (op m))
  let a : P := eS.inv.hom (eR.hom.hom b)
  refine ⟨a, ?_⟩
  apply moduleRoos_eq_of_coordinates (A ⋙ H)
  intro m
  rw [productComparison_coordinate]
  change (Pi.π (fun m : ℕ => A.obj (op m)) m).hom
      (eS.inv.hom (eR.hom.hom b)) =
    (Pi.π (fun m : ℕ => (A ⋙ H).obj (op m)) m).hom b
  rw [moduleRoos_product_inverse_coordinate, moduleRoos_product_coordinate]

/-- The original product comparison is an Iso with independent scalar/module universes. -/
theorem productComparison_isIso : IsIso q := by
  let e : H.obj P ≅ Q :=
    (LinearEquiv.ofBijective q.hom
      ⟨productComparison_injective f A, productComparison_surjective f A⟩).toModuleIso
  change IsIso e.hom
  infer_instance

/-- Preservation of just the displayed product follows from its actual native comparison. -/
theorem preservesDisplayedProduct :
    PreservesLimit (Discrete.functor (fun m : ℕ => A.obj (op m))) H := by
  letI : IsIso q := productComparison_isIso f A
  exact PreservesProduct.of_iso_comparison H (fun m : ℕ => A.obj (op m))

/-- Native finite cokernel preservation gives the actual restriction-of-scalars cokernel Iso. -/
theorem cokernelComparison_isIso : IsIso (SequentialRoos.cokernelComparison H A) := by
  letI := preservesDisplayedProduct f A
  exact SequentialRoos.cokernelComparison_isIso_of_preserved_product H A

/-- Native finite kernel preservation gives the original chosen-limit map Iso. -/
theorem limitPost_isIso : IsIso (limit.post A H) := by
  letI := preservesDisplayedProduct f A
  exact SequentialRoos.limitPost_isIso_of_preserved_roos_product_kernel H A

/-- The cokernel Iso retains the image of the original quotient projection. -/
@[reassoc]
theorem cokernelComparison_π :
    H.map (sequentialLimOneπ A) ≫ SequentialRoos.cokernelComparison H A =
      q ≫ sequentialLimOneπ (A ⋙ H) :=
  SequentialRoos.cokernelComparison_π H A

/-- The actual chosen-limit comparison retains the original full product inclusion. -/
@[reassoc]
theorem limitPost_toProduct :
    limit.post A H ≫ sequentialLimitToProduct (A ⋙ H) =
      H.map (sequentialLimitToProduct A) ≫ q :=
  SequentialRoos.limitPost_toProduct H A

end CategoryTheory.Limits.ModuleRoosRestriction
