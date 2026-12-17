/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.ProjectivePresentationCocycle
public import MathlibExt.Algebra.Category.ModuleCat.RegularPrincipalExtResolution
public import MathlibExt.Algebra.Category.ModuleCat.RegularLeftTensorUnit

/-!
# Explicit principal Ext cocycles and the original positive classes

The original positive principal Yoneda class is represented by the negative
regular Hom coefficient in the native projective Hom complex. The native
`extMk` constructor with the positive coefficient represents its negative.
This sign is inherited from the actual cone triangle comparison.

For every supplied projective resolution, an actual native identity lift
into the original two-term presentation gives an explicit single cocycle.
Its class, scalar-cokernel reader and native inverse Ext equivalence agree
with the existing positive class. Lift choices have equal classes. Right
and left modules, their original carrier heights and coefficients remain distinct.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open CochainComplex CochainComplex.HomComplex

namespace ModuleCat.RegularElement

universe u v

variable (R : Type u) [Ring R]

section Right

variable (M : ModuleCat.{max u v} Rᵐᵒᵖ)

/-- The original canonical native right Ext constructor has the earned negative Yoneda sign. -/
theorem canonicalRightExtMk_eq_neg (a : R) (ha : IsLeftRegular a) (m : M) :
    (projectiveResolution.{u, v} R a ha).extMk (regularHomFrom.{u, v} R M m) 2 rfl
        (by change (ProjectiveResolution.presentationComplex (sequence R a)).d 2 1 ≫
              regularHomFrom R M m = 0
            rw [ProjectiveResolution.presentationComplex_d_succ, Category.zero_comp]) =
      -quotientExtOneClass R M a ha m :=
  ProjectiveResolution.ofPresentation_extMk_eq_neg_extClass_comp
    (sequence R a) (sequence_shortExact R a ha) (regularHomFrom R M m)

/-- An actual identity lift gives the explicit negative-coefficient positive right Ext cocycle. -/
def rightPrincipalExtPositiveCocycle (a : R) (ha : IsLeftRegular a)
    (P : ProjectiveResolution (quotient.{u, v} R a))
    (φ : ProjectiveResolution.Hom P (projectiveResolution.{u, v} R a ha) (𝟙 _)) (m : M) :
    Cocycle P.cochainComplex ((singleFunctor (ModuleCat.{max u v} Rᵐᵒᵖ) 0).obj M) 1 :=
  ProjectiveResolution.resolutionPresentationCoefficientCocycle
    (sequence R a) (sequence_shortExact R a ha) P φ (-regularHomFrom R M m)

/-- The actual single cocycle has the original lifted degree-one coefficient, with its sign. -/
theorem rightPrincipalExtPositiveCocycle_v (a : R) (ha : IsLeftRegular a)
    (P : ProjectiveResolution (quotient.{u, v} R a))
    (φ : ProjectiveResolution.Hom P (projectiveResolution.{u, v} R a ha) (𝟙 _)) (m : M) :
    (rightPrincipalExtPositiveCocycle R M a ha P φ m).1.v (-1) 0 (by decide) =
      ((P.cochainComplexXIso (-1) 1 rfl).hom ≫ φ.hom.f 1 ≫ (-regularHomFrom R M m)) ≫
        (HomologicalComplex.singleObjXSelf (.up ℤ) 0 M).inv :=
  ProjectiveResolution.resolutionPresentationCoefficientCocycle_v
    (sequence R a) (sequence_shortExact R a ha) P φ (-regularHomFrom R M m)

/-- The explicit native negative cocycle is the existing positive supplied-model right class. -/
theorem rightPrincipalExtPositiveCocycle_mk (a : R) (ha : IsLeftRegular a)
    (P : ProjectiveResolution (quotient.{u, v} R a))
    (φ : ProjectiveResolution.Hom P (projectiveResolution.{u, v} R a ha) (𝟙 _)) (m : M) :
    CohomologyClass.mk (rightPrincipalExtPositiveCocycle R M a ha P φ m) =
      rightExtResolutionClass R M a ha P m :=
  ProjectiveResolution.resolutionPresentationPositiveCocycle_mk
    (sequence R a) (sequence_shortExact R a ha) P φ (regularHomFrom R M m)

/-- The native inverse projective Ext equivalence recovers the original positive right class. -/
theorem rightPrincipalExtPositiveCocycle_ext (a : R) (ha : IsLeftRegular a)
    (P : ProjectiveResolution (quotient.{u, v} R a))
    (φ : ProjectiveResolution.Hom P (projectiveResolution.{u, v} R a ha) (𝟙 _)) (m : M) :
    P.extEquivCohomologyClass.symm
        (CohomologyClass.mk (rightPrincipalExtPositiveCocycle R M a ha P φ m)) =
      quotientExtOneClass R M a ha m := by
  rw [rightPrincipalExtPositiveCocycle_mk]
  exact P.extEquivCohomologyClass.symm_apply_apply (quotientExtOneClass R M a ha m)

/-- The actual scalar-cokernel reader sends the explicit positive cocycle to the original `m`. -/
theorem rightPrincipalExtPositiveCocycle_read (a : R) (ha : IsLeftRegular a)
    (P : ProjectiveResolution (quotient.{u, v} R a))
    (φ : ProjectiveResolution.Hom P (projectiveResolution.{u, v} R a ha) (𝟙 _)) (m : M) :
    (rightExtResolutionOneIso R M a ha P).hom
        (CohomologyClass.mk (rightPrincipalExtPositiveCocycle R M a ha P φ m)) =
      cokernel.π (AddCommGrpCat.ofHom (coefficientRightAction R a M)) m := by
  rw [rightPrincipalExtPositiveCocycle_mk, rightExtResolutionClass_read]

/-- Different actual identity lifts give the same explicit positive right cocycle class. -/
theorem rightPrincipalExtPositiveCocycle_choice (a : R) (ha : IsLeftRegular a)
    (P : ProjectiveResolution (quotient.{u, v} R a))
    (φ ψ : ProjectiveResolution.Hom P (projectiveResolution.{u, v} R a ha) (𝟙 _)) (m : M) :
    CohomologyClass.mk (rightPrincipalExtPositiveCocycle R M a ha P φ m) =
      CohomologyClass.mk (rightPrincipalExtPositiveCocycle R M a ha P ψ m) := by
  rw [rightPrincipalExtPositiveCocycle_mk, rightPrincipalExtPositiveCocycle_mk]

/-- The actual native right Ext constructor on a supplied model has the same negative sign. -/
theorem rightPrincipalExtMk_lift_eq_neg (a : R) (ha : IsLeftRegular a)
    (P : ProjectiveResolution (quotient.{u, v} R a))
    (φ : ProjectiveResolution.Hom P (projectiveResolution.{u, v} R a ha) (𝟙 _)) (m : M) :
    P.extMk (φ.hom.f 1 ≫ regularHomFrom R M m) 2 rfl
        (ProjectiveResolution.presentationLift_coefficient_closed
          (sequence R a) (sequence_shortExact R a ha) P φ (regularHomFrom R M m)) =
      -quotientExtOneClass R M a ha m :=
  ProjectiveResolution.resolutionPresentation_extMk_eq_neg_extClass_comp
    (sequence R a) (sequence_shortExact R a ha) P φ (regularHomFrom R M m)

end Right

section Left

variable (N : ModuleCat.{max u v} R)

/-- The native original left presentation Ext constructor has the same negative Yoneda sign. -/
theorem canonicalLeftExtMk_eq_neg (a : R) (ha : IsRightRegular a) (n : N) :
    (ProjectiveResolution.ofPresentation (leftSequence.{u, v} R a)
      (leftSequence_shortExact R a ha)).extMk (leftRegularHomFrom R N n) 2 rfl
        (by change (ProjectiveResolution.presentationComplex (leftSequence R a)).d 2 1 ≫
              leftRegularHomFrom R N n = 0
            rw [ProjectiveResolution.presentationComplex_d_succ, Category.zero_comp]) =
      -leftQuotientExtOneClass R N a ha n :=
  ProjectiveResolution.ofPresentation_extMk_eq_neg_extClass_comp
    (leftSequence R a) (leftSequence_shortExact R a ha) (leftRegularHomFrom R N n)

/-- An actual native identity lift gives an explicit positive principal left Ext cocycle. -/
def leftPrincipalExtPositiveCocycle (a : R) (ha : IsRightRegular a)
    (P : ProjectiveResolution (leftQuotient.{u, v} R a))
    (φ : ProjectiveResolution.Hom P
      (ProjectiveResolution.ofPresentation (leftSequence R a) (leftSequence_shortExact R a ha))
      (𝟙 _)) (n : N) :
    Cocycle P.cochainComplex ((singleFunctor (ModuleCat.{max u v} R) 0).obj N) 1 :=
  ProjectiveResolution.resolutionPresentationCoefficientCocycle
    (leftSequence R a) (leftSequence_shortExact R a ha) P φ (-leftRegularHomFrom R N n)

/-- The actual principal left cocycle retains the signed original degree-one coefficient. -/
theorem leftPrincipalExtPositiveCocycle_v (a : R) (ha : IsRightRegular a)
    (P : ProjectiveResolution (leftQuotient.{u, v} R a))
    (φ : ProjectiveResolution.Hom P
      (ProjectiveResolution.ofPresentation (leftSequence R a) (leftSequence_shortExact R a ha))
      (𝟙 _)) (n : N) :
    (leftPrincipalExtPositiveCocycle R N a ha P φ n).1.v (-1) 0 (by decide) =
      ((P.cochainComplexXIso (-1) 1 rfl).hom ≫ φ.hom.f 1 ≫ (-leftRegularHomFrom R N n)) ≫
        (HomologicalComplex.singleObjXSelf (.up ℤ) 0 N).inv :=
  ProjectiveResolution.resolutionPresentationCoefficientCocycle_v
    (leftSequence R a) (leftSequence_shortExact R a ha) P φ (-leftRegularHomFrom R N n)

/-- The explicit negative left cocycle is the existing positive class in the supplied model. -/
theorem leftPrincipalExtPositiveCocycle_mk (a : R) (ha : IsRightRegular a)
    (P : ProjectiveResolution (leftQuotient.{u, v} R a))
    (φ : ProjectiveResolution.Hom P
      (ProjectiveResolution.ofPresentation (leftSequence R a) (leftSequence_shortExact R a ha))
      (𝟙 _)) (n : N) :
    CohomologyClass.mk (leftPrincipalExtPositiveCocycle R N a ha P φ n) =
      leftExtResolutionClass R N a ha P n :=
  ProjectiveResolution.resolutionPresentationPositiveCocycle_mk
    (leftSequence R a) (leftSequence_shortExact R a ha) P φ (leftRegularHomFrom R N n)

/-- The native inverse Ext equivalence recovers the original positive principal left class. -/
theorem leftPrincipalExtPositiveCocycle_ext (a : R) (ha : IsRightRegular a)
    (P : ProjectiveResolution (leftQuotient.{u, v} R a))
    (φ : ProjectiveResolution.Hom P
      (ProjectiveResolution.ofPresentation (leftSequence R a) (leftSequence_shortExact R a ha))
      (𝟙 _)) (n : N) :
    P.extEquivCohomologyClass.symm
        (CohomologyClass.mk (leftPrincipalExtPositiveCocycle R N a ha P φ n)) =
      leftQuotientExtOneClass R N a ha n := by
  rw [leftPrincipalExtPositiveCocycle_mk]
  exact P.extEquivCohomologyClass.symm_apply_apply (leftQuotientExtOneClass R N a ha n)

/-- The original left scalar-cokernel reader retains the positive coefficient `n`. -/
theorem leftPrincipalExtPositiveCocycle_read (a : R) (ha : IsRightRegular a)
    (P : ProjectiveResolution (leftQuotient.{u, v} R a))
    (φ : ProjectiveResolution.Hom P
      (ProjectiveResolution.ofPresentation (leftSequence R a) (leftSequence_shortExact R a ha))
      (𝟙 _)) (n : N) :
    (leftExtResolutionOneIso R N a ha P).hom
        (CohomologyClass.mk (leftPrincipalExtPositiveCocycle R N a ha P φ n)) =
      cokernel.π (AddCommGrpCat.ofHom (coefficientAction R a N)) n := by
  rw [leftPrincipalExtPositiveCocycle_mk, leftExtResolutionClass_read]

/-- Different actual identity lifts retain the same positive principal left cocycle class. -/
theorem leftPrincipalExtPositiveCocycle_choice (a : R) (ha : IsRightRegular a)
    (P : ProjectiveResolution (leftQuotient.{u, v} R a))
    (φ ψ : ProjectiveResolution.Hom P
      (ProjectiveResolution.ofPresentation (leftSequence R a) (leftSequence_shortExact R a ha))
      (𝟙 _)) (n : N) :
    CohomologyClass.mk (leftPrincipalExtPositiveCocycle R N a ha P φ n) =
      CohomologyClass.mk (leftPrincipalExtPositiveCocycle R N a ha P ψ n) := by
  rw [leftPrincipalExtPositiveCocycle_mk, leftPrincipalExtPositiveCocycle_mk]

end Left

end ModuleCat.RegularElement
