/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.RegularPrincipalExtCocycles
public import MathlibExt.Algebra.Category.ModuleCat.RegularPrincipalResolutionRingMaps

/-!
# Native maps of explicit positive principal Ext cocycle classes

Actual supplied-resolution presentation, coefficient and ring maps preserve
the explicit negative-cocycle representatives of the positive Yoneda classes.
Right Ext pulls back under `b*r=s*a` and reads as right multiplication by `r`;
left Ext pulls back under `r*b=a*s` and reads as left multiplication by `r`.

The native ring maps retain the original coefficient through restriction
of scalars. Source and target rings and projective models remain independent;
projectivity of a restricted resolution is not a premise.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open CochainComplex.HomComplex

namespace ModuleCat.RegularElement

universe u v uR uS

section Right

variable (R : Type u) [Ring R] (M : ModuleCat.{max u v} Rᵐᵒᵖ)

/-- Actual right presentation maps carry explicit positive classes by the original `m*r`. -/
theorem rightPrincipalExtPositiveCocycle_presentation (a b r s : R) (h : b * r = s * a)
    (ha : IsLeftRegular a) (hb : IsLeftRegular b)
    (P : ProjectiveResolution (quotient.{u, v} R a))
    (Q : ProjectiveResolution (quotient.{u, v} R b))
    (χ : ProjectiveResolution.Hom P Q (principalQuotientMap R a b r s h.symm))
    (φ : ProjectiveResolution.Hom P (projectiveResolution R a ha) (𝟙 _))
    (ψ : ProjectiveResolution.Hom Q (projectiveResolution R b hb) (𝟙 _)) (m : M) :
    rightExtResolutionMap R M P Q χ
        (CohomologyClass.mk (rightPrincipalExtPositiveCocycle R M b hb Q ψ m)) =
      CohomologyClass.mk (rightPrincipalExtPositiveCocycle R M a ha P φ
        (coefficientRightAction R r M m)) := by
  simpa only [rightPrincipalExtPositiveCocycle_mk] using
    rightExtResolutionMap_class R M a b r s h ha hb P Q χ m

/-- Native right-linear coefficient maps retain the explicit signed positive cocycle class. -/
theorem rightPrincipalExtPositiveCocycle_coefficient (a : R) (ha : IsLeftRegular a)
    (P : ProjectiveResolution (quotient.{u, v} R a))
    (φ : ProjectiveResolution.Hom P (projectiveResolution R a ha) (𝟙 _))
    (m : M) {M' : ModuleCat.{max u v} Rᵐᵒᵖ} (g : M ⟶ M') :
    rightExtResolutionCoefficientMap R M a P g
        (CohomologyClass.mk (rightPrincipalExtPositiveCocycle R M a ha P φ m)) =
      CohomologyClass.mk (rightPrincipalExtPositiveCocycle R M' a ha P φ (g.hom m)) := by
  simpa only [rightPrincipalExtPositiveCocycle_mk] using
    rightExtResolutionCoefficientMap_class R M a ha P m g

end Right

section Left

variable (R : Type u) [Ring R] (N : ModuleCat.{max u v} R)

/-- Actual left presentation maps carry explicit positive classes by the original `r*n`. -/
theorem leftPrincipalExtPositiveCocycle_presentation (a b r s : R) (h : r * b = a * s)
    (ha : IsRightRegular a) (hb : IsRightRegular b)
    (P : ProjectiveResolution (leftQuotient.{u, v} R a))
    (Q : ProjectiveResolution (leftQuotient.{u, v} R b))
    (χ : ProjectiveResolution.Hom P Q (leftQuotientMap R a b r s h))
    (φ : ProjectiveResolution.Hom P
      (ProjectiveResolution.ofPresentation (leftSequence R a) (leftSequence_shortExact R a ha))
      (𝟙 _))
    (ψ : ProjectiveResolution.Hom Q
      (ProjectiveResolution.ofPresentation (leftSequence R b) (leftSequence_shortExact R b hb))
      (𝟙 _)) (n : N) :
    leftExtResolutionMap R N P Q χ
        (CohomologyClass.mk (leftPrincipalExtPositiveCocycle R N b hb Q ψ n)) =
      CohomologyClass.mk (leftPrincipalExtPositiveCocycle R N a ha P φ (r • n)) := by
  simpa only [leftPrincipalExtPositiveCocycle_mk] using
    leftExtResolutionMap_class R N a b r s h ha hb P Q χ n

/-- Native left-linear coefficient maps retain the actual signed positive cocycle class. -/
theorem leftPrincipalExtPositiveCocycle_coefficient (a : R) (ha : IsRightRegular a)
    (P : ProjectiveResolution (leftQuotient.{u, v} R a))
    (φ : ProjectiveResolution.Hom P
      (ProjectiveResolution.ofPresentation (leftSequence R a) (leftSequence_shortExact R a ha))
      (𝟙 _)) (n : N) {N' : ModuleCat.{max u v} R} (g : N ⟶ N') :
    leftExtResolutionCoefficientMap R N a P g
        (CohomologyClass.mk (leftPrincipalExtPositiveCocycle R N a ha P φ n)) =
      CohomologyClass.mk (leftPrincipalExtPositiveCocycle R N' a ha P φ (g.hom n)) := by
  simpa only [leftPrincipalExtPositiveCocycle_mk] using
    leftExtResolutionCoefficientMap_class R N a ha P n g

end Left

section Ring

variable {R : Type uR} {S : Type uS} [Ring R] [Ring S] (f : R →+* S)

/-- The actual intrinsic right Ext ring map retains every explicit positive cocycle class. -/
theorem rightPrincipalExtPositiveCocycle_ring (M : ModuleCat.{max uR uS v} Sᵐᵒᵖ)
    (a : R) (ha : IsLeftRegular a) (hfa : IsLeftRegular (f a))
    (P : ProjectiveResolution (quotient.{uR, max uR uS v} R a))
    (Q : ProjectiveResolution (quotient.{uS, max uR uS v} S (f a)))
    (φ : ProjectiveResolution.Hom P (projectiveResolution R a ha) (𝟙 _))
    (ψ : ProjectiveResolution.Hom Q (projectiveResolution S (f a) hfa) (𝟙 _)) (m : M) :
    rightExtResolutionChangeOfRings f M a P Q
        (CohomologyClass.mk (rightPrincipalExtPositiveCocycle S M (f a) hfa Q ψ m)) =
      CohomologyClass.mk
        (rightPrincipalExtPositiveCocycle R (restrictedRightCoefficient f M) a ha P φ m) := by
  simpa only [rightPrincipalExtPositiveCocycle_mk] using
    rightExtResolutionChangeOfRings_class f M a P Q ha hfa m

/-- The actual intrinsic left Ext ring map retains every explicit positive cocycle class. -/
theorem leftPrincipalExtPositiveCocycle_ring (N : ModuleCat.{max uR uS v} S)
    (a : R) (ha : IsRightRegular a) (hfa : IsRightRegular (f a))
    (P : ProjectiveResolution (leftQuotient.{uR, max uR uS v} R a))
    (Q : ProjectiveResolution (leftQuotient.{uS, max uR uS v} S (f a)))
    (φ : ProjectiveResolution.Hom P
      (ProjectiveResolution.ofPresentation (leftSequence R a) (leftSequence_shortExact R a ha))
      (𝟙 _))
    (ψ : ProjectiveResolution.Hom Q
      (ProjectiveResolution.ofPresentation (leftSequence S (f a))
        (leftSequence_shortExact S (f a) hfa)) (𝟙 _)) (n : N) :
    leftExtResolutionChangeOfRings f N a P Q
        (CohomologyClass.mk (leftPrincipalExtPositiveCocycle S N (f a) hfa Q ψ n)) =
      CohomologyClass.mk
        (leftPrincipalExtPositiveCocycle R ((ModuleCat.restrictScalars f).obj N) a ha P φ n) := by
  simpa only [leftPrincipalExtPositiveCocycle_mk] using
    leftExtResolutionChangeOfRings_class f N a P Q ha hfa n

end Ring

end ModuleCat.RegularElement
