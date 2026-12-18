/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.CompatibleSequenceSourceReindexing

/-!
# Actual coefficient transformations under source-category reindexing

For F:D→C, native whiskerLeft F α is the actual coefficient transformation
of the reindexed original sequence functors. Evaluate each original containment
at F(X); this is precisely the data for the existing compatible native
restriction/mapQ transformations. Their actual components agree on original
subtype and quotient representatives, and respect both source and coefficient
composition without a new quotient transformation factory.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

namespace CategoryTheory.ShortComplex

universe uC vC uD vD uR v

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
  {R : Type uR} [Ring R] {L L' : C ⥤ ShortComplex (ModuleCat.{v} R)}
  (K : CompatibleSequenceSubmodules L) (K' : CompatibleSequenceSubmodules L')
  (α : L ⟶ L') (F : D ⥤ C)
  (h₁ : ∀ X, K.K₁ X ≤ (K'.K₁ X).comap (α.app X).τ₁.hom)
  (h₂ : ∀ X, K.K₂ X ≤ (K'.K₂ X).comap (α.app X).τ₂.hom)
  (h₃ : ∀ X, K.K₃ X ≤ (K'.K₃ X).comap (α.app X).τ₃.hom)

/-- **The reindexed quotient coefficient component is the actual original component at F(X).**
For X∈D and actual α, evaluate hᵢ at F(X) and use native whiskerLeft.
The existing quotient coefficient component is exactly the original component
at F(X), on unchanged original quotient carriers and representatives. No
expected coefficient naturality or isomorphism premise is used.

Source: derived here.
-/
theorem reindexedQuotientCoefficientApp (X : D) :
    compatibleQuotientCoefficientApp (K.reindex F) (K'.reindex F)
      (whiskerLeft F α) (fun X => h₁ (F.obj X))
      (fun X => h₂ (F.obj X)) (fun X => h₃ (F.obj X)) X =
      compatibleQuotientCoefficientApp K K' α h₁ h₂ h₃ (F.obj X) := rfl

/-- **The reindexed kernel coefficient component is the original restriction at F(X).**
For X∈D, the three native restrictions of (whiskerLeft F α)(X) are
the same actual original restrictions of α(FX). The source pullback retains
Kᵢ(FX),K'ᵢ(FX) and proves equality without assuming target-functor kernel
preservation or a desired kernel chart.

Source: derived here.
-/
theorem reindexedKernelCoefficientApp (X : D) :
    compatibleKernelCoefficientApp (K.reindex F) (K'.reindex F)
      (whiskerLeft F α) (fun X => h₁ (F.obj X))
      (fun X => h₂ (F.obj X)) (fun X => h₃ (F.obj X)) X =
      compatibleKernelCoefficientApp K K' α h₁ h₂ h₃ (F.obj X) := rfl

/-- **Source pullback respects actual coefficient/source interchange on quotient rows.**
For u:X→Y in D, the original quotient map on F.map u followed by
α(FY) equals α(FX) followed by the target original quotient map. This is
the original coefficient transformation's native naturality square, retaining
both actual routes and all original quotient endpoints.

Source: derived here.
-/
theorem reindexedQuotientCoefficient_source_square {X Y : D} (u : X ⟶ Y) :
    K.quotientRowFunctor.map (F.map u) ≫
        compatibleQuotientCoefficientApp K K' α h₁ h₂ h₃ (F.obj Y) =
      compatibleQuotientCoefficientApp K K' α h₁ h₂ h₃ (F.obj X) ≫
        K'.quotientRowFunctor.map (F.map u) :=
  compatibleQuotientCoefficient_source_interchange K K' α h₁ h₂ h₃ (F.map u)

/-- **Source pullback respects actual coefficient/source interchange on kernel rows.**
For u:X→Y, native restrictions commute with the original coefficient map
at F(X),F(Y). The resulting equality is the actual original naturality
square on F.map u; independent C,D worlds are preserved and no kernel
comparison outcome is supplied as data.

Source: derived here.
-/
theorem reindexedKernelCoefficient_source_square {X Y : D} (u : X ⟶ Y) :
    K.kernelRowFunctor.map (F.map u) ≫
        compatibleKernelCoefficientApp K K' α h₁ h₂ h₃ (F.obj Y) =
      compatibleKernelCoefficientApp K K' α h₁ h₂ h₃ (F.obj X) ≫
        K'.kernelRowFunctor.map (F.map u) :=
  compatibleKernelCoefficient_source_interchange K K' α h₁ h₂ h₃ (F.map u)

end CategoryTheory.ShortComplex
