/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.CompatibleSequenceSourceTransformationCoherence
public import MathlibExt.Algebra.Homology.ShortComplex.CompatibleSequenceReindexedCoefficients

/-!
# Mixed actual source-coordinate and coefficient squares

Let η:F→G reindex original source coordinates and α:L→L' change actual
original coefficient sequences. Their two orders use L.map(ηX);α(GX) and
α(FX);L'.map(ηX). Original α naturality makes those actual row maps equal.
Native compatible restrictions and mapQ inherit the same square. The precise
submodule containments concern original α components and source arrows; no
expected quotient transformation or exactness outcome is assumed.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe uC vC uD vD uR v

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
  {R : Type uR} [Ring R] {L L' : C ⥤ ShortComplex (ModuleCat.{v} R)}
  (K : CompatibleSequenceSubmodules L) (K' : CompatibleSequenceSubmodules L')
  {F G : D ⥤ C} (η : F ⟶ G) (α : L ⟶ L')
  (h₁ : ∀ X, K.K₁ X ≤ (K'.K₁ X).comap (α.app X).τ₁.hom)
  (h₂ : ∀ X, K.K₂ X ≤ (K'.K₂ X).comap (α.app X).τ₂.hom)
  (h₃ : ∀ X, K.K₃ X ≤ (K'.K₃ X).comap (α.app X).τ₃.hom)

/-- **Actual source-coordinate and quotient coefficient transport commute.**
For X∈D, first apply the original quotient source map on η(X), then
α(GX). This equals α(FX) followed by the target original quotient source
map. Native quotient naturality of α gives the equality on the same original
quotient row endpoints, independent of finiteness or target tensor exactness.

Source: derived here.
-/
theorem mixedSourceQuotientCoefficient_square (X : D) :
    (K.sourceQuotientNatTrans η).app X ≫
        compatibleQuotientCoefficientApp K K' α h₁ h₂ h₃ (G.obj X) =
      compatibleQuotientCoefficientApp K K' α h₁ h₂ h₃ (F.obj X) ≫
        (K'.sourceQuotientNatTrans η).app X :=
  compatibleQuotientCoefficient_source_interchange K K' α h₁ h₂ h₃ (η.app X)

/-- **Actual source-coordinate and kernel coefficient transport commute.**
For X, the restricted map of η(X) followed by original α(GX) equals
the original restricted α(FX) followed by the target source restriction.
The existing native compatible kernel naturality applies to the actual arrow,
retaining independent source universes and original kernel objects.

Source: derived here.
-/
theorem mixedSourceKernelCoefficient_square (X : D) :
    (K.sourceKernelNatTrans η).app X ≫
        compatibleKernelCoefficientApp K K' α h₁ h₂ h₃ (G.obj X) =
      compatibleKernelCoefficientApp K K' α h₁ h₂ h₃ (F.obj X) ≫
        (K'.sourceKernelNatTrans η).app X :=
  compatibleKernelCoefficient_source_interchange K K' α h₁ h₂ h₃ (η.app X)

end CategoryTheory.ShortComplex
