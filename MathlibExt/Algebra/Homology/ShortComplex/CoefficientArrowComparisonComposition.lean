/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels

/-!
# Ordered composition of actual coefficient-arrow kernel and cokernel maps

Let C,D be categories with zero morphisms and independent universes, with
kernels and cokernels in D. For arbitrary F,G,H:C⥤D, actual transformations
τ:F⟶G,υ:G⟶H and S:ShortComplex C, the native kernel maps on S.g and
cokernel maps on S.f compose in the order of the coefficient transformations.

These equations use only the native inclusion/projection characteristics.
Neither coefficient zero preservation nor source exactness is required.
They identify the actual relative objects of the composite with those in
the existing native kernel-cokernel composition sequence.

Source: native kernel.lift_ι, cokernel.π_desc and categorical associativity.
-/

public section

universe uC vC uD vD

namespace CategoryTheory.ShortComplex

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
variable {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]

/-- **The actual coefficient kernel map of a composite is the ordered composite of kernel maps.**

For C,D,S,F,G,H,τ,υ with kernels in D, write kτ and kυ for the native
kernel maps of the original coefficient squares on S.g. Then
\[
 k_{\tau\upsilon}=k_\tau k_\upsilon.
\]
Products are diagrammatic and retain the original component order.

Source: native kernel-map inclusion characteristics. -/
lemma coefficientKernelMap_comp [HasKernels D]
    (S : ShortComplex C) {F G H : C ⥤ D} (τ : F ⟶ G) (υ : G ⟶ H) :
    kernel.map (F.map S.g) (H.map S.g)
        ((τ ≫ υ).app S.X₂) ((τ ≫ υ).app S.X₃) ((τ ≫ υ).naturality S.g) =
      kernel.map (F.map S.g) (G.map S.g)
        (τ.app S.X₂) (τ.app S.X₃) (τ.naturality S.g) ≫
      kernel.map (G.map S.g) (H.map S.g)
        (υ.app S.X₂) (υ.app S.X₃) (υ.naturality S.g) := by
  let kτ := kernel.map (F.map S.g) (G.map S.g)
    (τ.app S.X₂) (τ.app S.X₃) (τ.naturality S.g)
  let kυ := kernel.map (G.map S.g) (H.map S.g)
    (υ.app S.X₂) (υ.app S.X₃) (υ.naturality S.g)
  apply (cancel_mono (kernel.ι (H.map S.g))).1
  calc
    kernel.map (F.map S.g) (H.map S.g)
        ((τ ≫ υ).app S.X₂) ((τ ≫ υ).app S.X₃) ((τ ≫ υ).naturality S.g) ≫
        kernel.ι (H.map S.g) =
        kernel.ι (F.map S.g) ≫ (τ.app S.X₂ ≫ υ.app S.X₂) := kernel.lift_ι _ _ _
    _ = (kernel.ι (F.map S.g) ≫ τ.app S.X₂) ≫ υ.app S.X₂ :=
      (Category.assoc _ _ _).symm
    _ = (kτ ≫ kernel.ι (G.map S.g)) ≫ υ.app S.X₂ :=
      congrArg (fun z => z ≫ υ.app S.X₂) (kernel.lift_ι _ _ _).symm
    _ = kτ ≫ (kernel.ι (G.map S.g) ≫ υ.app S.X₂) := Category.assoc _ _ _
    _ = kτ ≫ (kυ ≫ kernel.ι (H.map S.g)) :=
      congrArg (fun z => kτ ≫ z) (kernel.lift_ι _ _ _).symm
    _ = (kτ ≫ kυ) ≫ kernel.ι (H.map S.g) := (Category.assoc _ _ _).symm

/-- **The actual coefficient cokernel map of a composite is the ordered composite
of cokernel maps.**

For the same data with cokernels in D, write qτ and qυ for the native
cokernel maps of the coefficient squares on S.f. Then
\[
 q_{\tau\upsilon}=q_\tau q_\upsilon.
\]
The original projection square fixes the order without coefficient exactness.

Source: native cokernel-map projection characteristics. -/
lemma coefficientCokernelMap_comp [HasCokernels D]
    (S : ShortComplex C) {F G H : C ⥤ D} (τ : F ⟶ G) (υ : G ⟶ H) :
    cokernel.map (F.map S.f) (H.map S.f)
        ((τ ≫ υ).app S.X₁) ((τ ≫ υ).app S.X₂) ((τ ≫ υ).naturality S.f) =
      cokernel.map (F.map S.f) (G.map S.f)
        (τ.app S.X₁) (τ.app S.X₂) (τ.naturality S.f) ≫
      cokernel.map (G.map S.f) (H.map S.f)
        (υ.app S.X₁) (υ.app S.X₂) (υ.naturality S.f) := by
  let qτ := cokernel.map (F.map S.f) (G.map S.f)
    (τ.app S.X₁) (τ.app S.X₂) (τ.naturality S.f)
  let qυ := cokernel.map (G.map S.f) (H.map S.f)
    (υ.app S.X₁) (υ.app S.X₂) (υ.naturality S.f)
  apply (cancel_epi (cokernel.π (F.map S.f))).1
  calc
    cokernel.π (F.map S.f) ≫ cokernel.map (F.map S.f) (H.map S.f)
        ((τ ≫ υ).app S.X₁) ((τ ≫ υ).app S.X₂) ((τ ≫ υ).naturality S.f) =
        (τ.app S.X₂ ≫ υ.app S.X₂) ≫ cokernel.π (H.map S.f) := cokernel.π_desc _ _ _
    _ = τ.app S.X₂ ≫ (υ.app S.X₂ ≫ cokernel.π (H.map S.f)) := Category.assoc _ _ _
    _ = τ.app S.X₂ ≫ (cokernel.π (G.map S.f) ≫ qυ) :=
      congrArg (fun z => τ.app S.X₂ ≫ z) (cokernel.π_desc _ _ _).symm
    _ = (τ.app S.X₂ ≫ cokernel.π (G.map S.f)) ≫ qυ :=
      (Category.assoc _ _ _).symm
    _ = (cokernel.π (F.map S.f) ≫ qτ) ≫ qυ :=
      congrArg (fun z => z ≫ qυ) (cokernel.π_desc _ _ _).symm
    _ = cokernel.π (F.map S.f) ≫ (qτ ≫ qυ) := Category.assoc _ _ _

end CategoryTheory.ShortComplex
