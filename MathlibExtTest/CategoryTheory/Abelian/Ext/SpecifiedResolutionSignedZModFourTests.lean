/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.PrincipalCocycleCompatibility
public import MathlibExtTest.Algebra.Category.ModuleCat.PrincipalLeftTorExtCocycleZModFourTests
public import MathlibExtTest.Algebra.Category.ModuleCat.RegularPrincipalExtMatrixTests
import Mathlib.Tactic

/-!
# Signed native ExtMk maps for the published nonflat principal ZMod(4)[X] model

The original ring, coefficient, chosen resolution and actual native identity
lift are retained. The general original-arrow ExtMk reader gives the published
positive class; the opposite cocycle gives its negative. Scalar-two coefficient
and actual presentation maps retain that sign, with a nonzero class of two.

The native degree-zero unit cup and coefficient cups retain the original
cocycle and Ext readers. Polynomial coefficient reduction from integers to
ZMod(4) retains the positive and negative classes in independently supplied
source and target models. Every map uses existing native/public constructors;
no periodic API, Ext functor or projective resolution foundation is added.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits MulOpposite
open CochainComplex CochainComplex.HomComplex ModuleCat.RegularElement
open MathlibExtTest.RegularPrincipalResolutionZModFour
open MathlibExtTest.PrincipalLeftTorExtCocycleZModFour

namespace MathlibExtTest.SpecifiedResolutionSignedZModFour

def zOne := rightPrincipalExtPositiveCocycle R M Polynomial.X X_leftRegular Q
  rightChosenToCanonical (1 : k)
def zTwo := rightPrincipalExtPositiveCocycle R M Polynomial.X X_leftRegular Q
  rightChosenToCanonical (2 : k)
def cOne := CohomologyClass.mk zOne
def cTwo := CohomologyClass.mk zTwo
def eOne : Ext (quotient.{0, 0} R Polynomial.X) M 1 :=
  Q.extMk (ProjectiveResolution.singleCocycleArrow Q 1 zOne) 2 rfl
    (ProjectiveResolution.singleCocycleArrow_closed Q 1 zOne)
def eTwo : Ext (quotient.{0, 0} R Polynomial.X) M 1 :=
  Q.extMk (ProjectiveResolution.singleCocycleArrow Q 1 zTwo) 2 rfl
    (ProjectiveResolution.singleCocycleArrow_closed Q 1 zTwo)
def eNegative : Ext (quotient.{0, 0} R Polynomial.X) M 1 :=
  Q.extMk (ProjectiveResolution.singleCocycleArrow Q 1 (-zOne)) 2 rfl
    (ProjectiveResolution.singleCocycleArrow_closed Q 1 (-zOne))

theorem eOne_positive : eOne = quotientExtOneClass R M Polynomial.X X_leftRegular (1 : k) :=
  rightPrincipalExtPositiveCocycle_extMk R M Polynomial.X X_leftRegular Q rightChosenToCanonical 1

theorem eTwo_positive : eTwo = quotientExtOneClass R M Polynomial.X X_leftRegular (2 : k) :=
  rightPrincipalExtPositiveCocycle_extMk R M Polynomial.X X_leftRegular Q rightChosenToCanonical 2

theorem eNegative_sign : eNegative = -eOne := by
  simp only [eNegative, eOne, ProjectiveResolution.extMk_singleCocycle_eq,
    CohomologyClass.mk_neg, ProjectiveResolution.extEquivCohomologyClass_symm_neg]

theorem eOne_ne_zero : eOne ≠ 0 := by
  rw [eOne_positive]
  exact quotientExtOneClass_ne_zero_of_action_zero R M Polynomial.X X_leftRegular 1
    right_action_X_zero one_ne_zero

theorem eTwo_ne_zero : eTwo ≠ 0 := by
  rw [eTwo_positive]
  exact quotientExtOneClass_ne_zero_of_action_zero R M Polynomial.X X_leftRegular 2
    right_action_X_zero (by decide)

theorem eNegative_ne_zero : eNegative ≠ 0 := by
  rw [eNegative_sign, neg_ne_zero]
  exact eOne_ne_zero

theorem eNegative_ne_eOne : eNegative ≠ eOne := by
  rw [eNegative_sign, eOne_positive]
  simpa only [rawCanonical_sign] using rawCanonical_ne_positive

/-- The nonzero first class has zero positive-degree-one cups in the two-term principal model. -/
theorem positive_degree_one_cup_zero (b : Ext M M 1) : eOne.comp b rfl = 0 :=
  quotientExt_succ_succ_eq_zero R Polynomial.X X_leftRegular M 0 (eOne.comp b rfl)

def cUnit := CohomologyClass.mk (Cocycle.ofHom (𝟙 Q.cochainComplex))
def cCoefficient := CohomologyClass.mk
  (Cocycle.ofHom ((singleFunctor (ModuleCat.{0} Rᵐᵒᵖ) 0).map twoM))

theorem unit_cup : CohomologyClass.comp cUnit cOne (zero_add 1) = cOne := by
  simp only [cUnit, CohomologyClass.comp_ofHom_left, CohomologyClass.precompMap_id,
    AddMonoidHom.id_apply]

theorem unit_cup_nonzero : CohomologyClass.comp cUnit cOne (zero_add 1) ≠ 0 := by
  rw [unit_cup]
  exact rightPositive_ne_zero

theorem coefficient_cup_two : CohomologyClass.comp cOne cCoefficient (add_zero 1) = cTwo := by
  rw [cCoefficient, CohomologyClass.comp_ofHom_right]
  change rightExtResolutionCoefficientMap R M Polynomial.X Q twoM cOne = cTwo
  exact actual_signed_right_coefficient

theorem coefficient_cup_nonzero : CohomologyClass.comp cOne cCoefficient (add_zero 1) ≠ 0 := by
  rw [coefficient_cup_two]
  simpa only [cTwo, zTwo, rightPrincipalExtPositiveCocycle_mk] using extChosen_two_ne_zero

theorem coefficient_cup_twice_zero : CohomologyClass.comp cTwo cCoefficient (add_zero 1) = 0 := by
  rw [cCoefficient, CohomologyClass.comp_ofHom_right]
  change rightExtResolutionCoefficientMap R M Polynomial.X Q twoM cTwo = 0
  simpa only [cTwo, zTwo, rightPrincipalExtPositiveCocycle_mk] using actual_ext_two_twice_zero

theorem coefficient_cup_reader : Q.extEquivCohomologyClass.symm
    (CohomologyClass.comp cOne cCoefficient (add_zero 1)) = eTwo := by
  rw [coefficient_cup_two]
  exact (ProjectiveResolution.extMk_singleCocycle_eq Q 1 zTwo).symm

theorem eOne_coefficient : eOne.comp (Ext.mk₀ twoM) (add_zero 1) = eTwo := by
  have h := ProjectiveResolution.extEquivCohomologyClass_symm_postcomp Q 1 twoM cOne
  rw [← CohomologyClass.comp_ofHom_right, coefficient_cup_reader] at h
  simpa only [eOne, cOne, ProjectiveResolution.extMk_singleCocycle_eq] using h.symm

theorem eNegative_coefficient : eNegative.comp (Ext.mk₀ twoM) (add_zero 1) = -eTwo := by
  rw [eNegative_sign, Ext.neg_comp, eOne_coefficient]

theorem native_unit_negative_cup : (Ext.mk₀ (𝟙 (quotient.{0, 0} R Polynomial.X))).comp
    eNegative (zero_add 1) = eNegative := Ext.mk₀_id_comp eNegative

theorem actual_model_unit_cup :
    (ProjectiveResolution.modelExtClass Q Q 0 cUnit).comp eOne (zero_add 1) = eOne := by
  letI := HasDerivedCategory.standard (ModuleCat.{0} Rᵐᵒᵖ)
  have h := ProjectiveResolution.modelExtClass_comp_single Q Q 0 1 1 (zero_add 1) cUnit cOne
  rw [unit_cup] at h
  simpa only [eOne, cOne, ProjectiveResolution.extMk_singleCocycle_eq] using h

def qTwo := principalQuotientMap R Polynomial.X Polynomial.X
  (Polynomial.C (2 : k)) (Polynomial.C (2 : k)) (mul_comm _ _)
def qTwoLift : ProjectiveResolution.Hom Q Q qTwo where
  hom := ProjectiveResolution.lift qTwo Q Q
  hom_f_zero_comp_π_f_zero := by
    simpa only [ChainComplex.single₀_map_f_zero] using
      ProjectiveResolution.lift_commutes_zero qTwo Q Q

theorem presentation_positive : (Ext.mk₀ qTwo).comp eOne (zero_add 1) = eTwo := by
  have h2 : coefficientRightAction R (Polynomial.C (2 : k)) M (1 : k) = 2 := by
    change (1 : k) * evaluation (Polynomial.C (2 : k)) = 2
    simp [evaluation]
  simpa only [qTwo, eOne_positive, eTwo_positive, h2] using
    quotientExtOnePullback_class R M Polynomial.X Polynomial.X
      (Polynomial.C (2 : k)) (Polynomial.C (2 : k)) (mul_comm _ _) X_leftRegular X_leftRegular 1

theorem presentation_general_ExtMk :
    Q.extMk (ProjectiveResolution.singleCocycleArrow Q 1 (zOne.precomp qTwoLift.hom')) 2 rfl
      (ProjectiveResolution.singleCocycleArrow_closed Q 1 _) = eTwo := by
  rw [ProjectiveResolution.extMk_singleCocycle_precomp, presentation_positive]

theorem presentation_general_negative_ExtMk :
    Q.extMk (ProjectiveResolution.singleCocycleArrow Q 1 ((-zOne).precomp qTwoLift.hom')) 2 rfl
      (ProjectiveResolution.singleCocycleArrow_closed Q 1 _) = -eTwo := by
  rw [ProjectiveResolution.extMk_singleCocycle_precomp]
  change (Ext.mk₀ qTwo).comp eNegative (zero_add 1) = -eTwo
  rw [eNegative_sign, Ext.comp_neg, presentation_positive]

theorem original_identity_lift_reader :
    P.extMk (ProjectiveResolution.singleCocycleArrow P 1 (zOne.precomp canonicalToChosen.hom'))
      2 rfl (ProjectiveResolution.singleCocycleArrow_closed P 1 _) = eOne := by
  rw [ProjectiveResolution.extMk_singleCocycle_precomp]
  exact Ext.mk₀_id_comp eOne

abbrev R₀ := Polynomial ℤ
def reduction : R₀ →+* R := Polynomial.mapRingHom (Int.castRingHom k)
theorem reduction_X : reduction Polynomial.X = Polynomial.X := by
  change Polynomial.map (Int.castRingHom k) Polynomial.X = Polynomial.X
  exact Polynomial.map_X _

def sourceRegular : IsLeftRegular (Polynomial.X : R₀) :=
  MathlibExtTest.RegularPrincipalExtMatrix.X_leftRegular ℤ
def mappedRegular : IsLeftRegular (reduction Polynomial.X) := by
  rw [reduction_X]
  exact X_leftRegular
abbrev M₀ := restrictedRightCoefficient reduction M
abbrev P₀ := CategoryTheory.projectiveResolution (quotient.{0, 0} R₀ Polynomial.X)
def Qmapped : ProjectiveResolution (quotient.{0, 0} R (reduction Polynomial.X)) := by
  rw [reduction_X]
  exact Q
def sourceLift : ProjectiveResolution.Hom P₀ (projectiveResolution R₀ Polynomial.X sourceRegular)
    (𝟙 _) where
  hom := ProjectiveResolution.lift (𝟙 _) P₀ (projectiveResolution R₀ Polynomial.X sourceRegular)
  hom_f_zero_comp_π_f_zero := by
    simpa only [ChainComplex.single₀_map_f_zero] using ProjectiveResolution.lift_commutes_zero
      (𝟙 _) P₀ (projectiveResolution R₀ Polynomial.X sourceRegular)
def mappedLift : ProjectiveResolution.Hom Qmapped
    (projectiveResolution R (reduction Polynomial.X) mappedRegular) (𝟙 _) where
  hom := ProjectiveResolution.lift (𝟙 _) Qmapped
    (projectiveResolution R (reduction Polynomial.X) mappedRegular)
  hom_f_zero_comp_π_f_zero := by
    simpa only [ChainComplex.single₀_map_f_zero] using ProjectiveResolution.lift_commutes_zero
      (𝟙 _) Qmapped (projectiveResolution R (reduction Polynomial.X) mappedRegular)
def sourceCocycle := rightPrincipalExtPositiveCocycle R₀ M₀ Polynomial.X sourceRegular P₀ sourceLift
  (1 : k)
def mappedCocycle := rightPrincipalExtPositiveCocycle R M (reduction Polynomial.X) mappedRegular
  Qmapped mappedLift (1 : k)
def sourceExt : Ext (quotient.{0, 0} R₀ Polynomial.X) M₀ 1 :=
  P₀.extMk (ProjectiveResolution.singleCocycleArrow P₀ 1 sourceCocycle) 2 rfl
    (ProjectiveResolution.singleCocycleArrow_closed P₀ 1 _)
def mappedExt : Ext (quotient.{0, 0} R (reduction Polynomial.X)) M 1 :=
  Qmapped.extMk (ProjectiveResolution.singleCocycleArrow Qmapped 1 mappedCocycle) 2 rfl
    (ProjectiveResolution.singleCocycleArrow_closed Qmapped 1 _)

theorem polynomial_ring_natural_ExtMk : quotientExtOneChangeOfRings reduction M Polynomial.X
    mappedExt = sourceExt := by
  simpa only [mappedExt, sourceExt, mappedCocycle, sourceCocycle,
    rightPrincipalExtPositiveCocycle_extMk] using
      quotientExtOneChangeOfRings_class reduction M Polynomial.X sourceRegular mappedRegular 1

def sourceNegativeExt : Ext (quotient.{0, 0} R₀ Polynomial.X) M₀ 1 :=
  P₀.extMk (ProjectiveResolution.singleCocycleArrow P₀ 1 (-sourceCocycle)) 2 rfl
    (ProjectiveResolution.singleCocycleArrow_closed P₀ 1 _)
def mappedNegativeExt : Ext (quotient.{0, 0} R (reduction Polynomial.X)) M 1 :=
  Qmapped.extMk (ProjectiveResolution.singleCocycleArrow Qmapped 1 (-mappedCocycle)) 2 rfl
    (ProjectiveResolution.singleCocycleArrow_closed Qmapped 1 _)

theorem sourceNegativeExt_sign : sourceNegativeExt = -sourceExt := by
  simp only [sourceNegativeExt, sourceExt, ProjectiveResolution.extMk_singleCocycle_eq,
    CohomologyClass.mk_neg, ProjectiveResolution.extEquivCohomologyClass_symm_neg]

theorem mappedNegativeExt_sign : mappedNegativeExt = -mappedExt := by
  simp only [mappedNegativeExt, mappedExt, ProjectiveResolution.extMk_singleCocycle_eq,
    CohomologyClass.mk_neg, ProjectiveResolution.extEquivCohomologyClass_symm_neg]

theorem polynomial_ring_negative_sign : quotientExtOneChangeOfRings reduction M Polynomial.X
    (-mappedExt) = -sourceExt := by
  rw [map_neg, polynomial_ring_natural_ExtMk]

theorem polynomial_ring_native_negative_ExtMk :
    quotientExtOneChangeOfRings reduction M Polynomial.X mappedNegativeExt = sourceNegativeExt := by
  rw [mappedNegativeExt_sign, sourceNegativeExt_sign, polynomial_ring_negative_sign]

theorem polynomial_source_ExtMk_ne_zero : sourceExt ≠ 0 := by
  change P₀.extMk (ProjectiveResolution.singleCocycleArrow P₀ 1
      (rightPrincipalExtPositiveCocycle R₀ M₀ Polynomial.X sourceRegular P₀ sourceLift (1 : k)))
      2 rfl _ ≠ 0
  rw [rightPrincipalExtPositiveCocycle_extMk]
  apply quotientExtOneClass_ne_zero_of_action_zero R₀ M₀ Polynomial.X sourceRegular 1
  · apply AddMonoidHom.ext
    intro m
    change op (reduction Polynomial.X) • m = 0
    rw [reduction_X]
    exact right_X_smul_zero m
  · exact one_ne_zero

theorem polynomial_ring_negative_ne_zero : quotientExtOneChangeOfRings reduction M Polynomial.X
    (-mappedExt) ≠ 0 := by
  rw [polynomial_ring_negative_sign, neg_ne_zero]
  exact polynomial_source_ExtMk_ne_zero

theorem polynomial_ring_native_negative_ne_zero :
    quotientExtOneChangeOfRings reduction M Polynomial.X mappedNegativeExt ≠ 0 := by
  rw [mappedNegativeExt_sign]
  exact polynomial_ring_negative_ne_zero

end MathlibExtTest.SpecifiedResolutionSignedZModFour
