/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.SequenceOperatorFamilyExactnessConnectingMaps
public import MathlibExt.Algebra.Homology.ShortComplex.CompatibleSequenceCoefficientConnectingMaps

/-!
# Actual coefficient-family intertwiners give kernel/quotient functor transformations

For original L,L' with actual operator families A,A', a genuine coefficient
transformation α:L→L' may intertwine families through three target-to-source
selectors. These original component equations earn the three compatible-kernel
containments. Native restriction/mapQ therefore give the actual coefficient
transformations of original kernel and quotient functors, without expected
kernel invariance, quotient map or connecting-map outcome fields.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

open MathlibExt.RelationKernelLattice

universe uC vC uR v uJ uK uH uJ' uK' uH'

variable {C : Type uC} [Category.{vC} C] {R : Type uR} [Ring R]
  {L L' : C ⥤ ShortComplex (ModuleCat.{v} R)}
  {J : Type uJ} {K : Type uK} {H : Type uH}
  {J' : Type uJ'} {K' : Type uK'} {H' : Type uH'}
  (A : SequenceOperatorFamilies L (J := J) (K := K) (H := H))
  (A' : SequenceOperatorFamilies L' (J := J') (K := K') (H := H'))
  (α : L ⟶ L') (r₁ : J' → J) (r₂ : K' → K) (r₃ : H' → H)
  (h₁ : ∀ X j, (α.app X).τ₁.hom.comp (A.a X (r₁ j)) =
    (A'.a X j).comp (α.app X).τ₁.hom)
  (h₂ : ∀ X k, (α.app X).τ₂.hom.comp (A.b X (r₂ k)) =
    (A'.b X k).comp (α.app X).τ₂.hom)
  (h₃ : ∀ X h, (α.app X).τ₃.hom.comp (A.c X (r₃ h)) =
    (A'.c X h).comp (α.app X).τ₃.hom)

/-- **Actual first coefficient-family squares earn first common-kernel containment.**
For original X and target-to-source selector r₁, α(X).τ₁ intertwines each
original first operator with its selected target operator. Native family kernel
containment gives K₁(X)⊆α₁(X)⁻¹K'₁(X), with no selector surjectivity or
expected quotient transformation premise.

Source: derived here.
-/
theorem coefficientFamily_first_containment (X : C) :
    A.compatibleKernels.K₁ X ≤ (A'.compatibleKernels.K₁ X).comap (α.app X).τ₁.hom :=
  familyIntertwiner_kernel_containment (A.a X) (A'.a X) r₁ (α.app X).τ₁.hom (h₁ X)

/-- **Actual middle coefficient-family squares earn middle common-kernel containment.**
For original X, the actual h₂ and selector r₂ make α(X).τ₂ preserve the
middle original common kernels. This is precisely the native quotient/restriction
containment, derived from actual operator equations rather than supplied as data.

Source: derived here.
-/
theorem coefficientFamily_middle_containment (X : C) :
    A.compatibleKernels.K₂ X ≤ (A'.compatibleKernels.K₂ X).comap (α.app X).τ₂.hom :=
  familyIntertwiner_kernel_containment (A.b X) (A'.b X) r₂ (α.app X).τ₂.hom (h₂ X)

/-- **Actual final coefficient-family squares earn final common-kernel containment.**
For original X, α(X).τ₃ and h₃ with selector r₃ preserve the final
simultaneous kernel. No final-kernel lifting or quotient-row exactness is assumed
for this containment; it uses only the actual original coefficient square.

Source: derived here.
-/
theorem coefficientFamily_last_containment (X : C) :
    A.compatibleKernels.K₃ X ≤ (A'.compatibleKernels.K₃ X).comap (α.app X).τ₃.hom :=
  familyIntertwiner_kernel_containment (A.c X) (A'.c X) r₃ (α.app X).τ₃.hom (h₃ X)

/-- **Actual coefficient-family intertwiners give the original quotient-functor transformation.**
For α,A,A',rᵢ,hᵢ, the three earned compatible-kernel containments construct
native compatibleQuotientCoefficientNatTrans. Its maps retain the original
quotient representatives and actual α naturality; no expected quotient map,
model isomorphism or invariant-kernel outcome is assumed.

Source: derived here.
-/
def coefficientFamilyQuotientNatTrans :
    A.compatibleKernels.quotientRowFunctor ⟶ A'.compatibleKernels.quotientRowFunctor :=
  compatibleQuotientCoefficientNatTrans A.compatibleKernels A'.compatibleKernels α
    (coefficientFamily_first_containment A A' α r₁ h₁)
    (coefficientFamily_middle_containment A A' α r₂ h₂)
    (coefficientFamily_last_containment A A' α r₃ h₃)

/-- **Actual coefficient-family intertwiners give the original kernel-functor transformation.**
For the same actual source/coefficient equations, native compatible kernel
restriction gives a natural transformation between the original kernel row
functors. Every containment is earned from its own selected family equation;
no expected natural kernel map or scalar-ring homomorphism factory is introduced.

Source: derived here.
-/
def coefficientFamilyKernelNatTrans :
    A.compatibleKernels.kernelRowFunctor ⟶ A'.compatibleKernels.kernelRowFunctor :=
  compatibleKernelCoefficientNatTrans A.compatibleKernels A'.compatibleKernels α
    (coefficientFamily_first_containment A A' α r₁ h₁)
    (coefficientFamily_middle_containment A A' α r₂ h₂)
    (coefficientFamily_last_containment A A' α r₃ h₃)

end CategoryTheory.ShortComplex
