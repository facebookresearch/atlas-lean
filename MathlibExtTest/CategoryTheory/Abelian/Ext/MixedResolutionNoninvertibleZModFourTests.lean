/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.MixedResolutionCocycleReaders
public import MathlibExt.CategoryTheory.Abelian.Ext.MixedResolutionComparison
public import MathlibExt.CategoryTheory.Abelian.Ext.MixedResolutionCompositionNaturality
public import MathlibExt.CategoryTheory.Abelian.Ext.MixedResolutionCompositionLaws
public import MathlibExtTest.CategoryTheory.Abelian.Ext.SpecifiedInjectiveSignedZModFourTests
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Projective

/-!
# Actual noninvertible mixed classes over the published nonflat ZMod(4)[X] coefficient

Every class is defined from an actual cocycle or complex map before its
Ext value is read. The original projective positive cocycles are
postcomposed by the supplied injective augmentation. Native scalar-two
injective descents send the nonzero class of one to the nonzero class
of two and then zero. Both the coefficient arrow and its actual
injective chain map are noninvertible.

The original native canonical/chosen projective comparison and the
noninvertible coefficient map give an actual two-model transition
with the same nonzero and zero images. Native mixed unit and coefficient
classes are original augmentation cocycles, and their mixed products
retain the same Yoneda readers. The distinct negative class and actual
scalar-two presentation pullback are retained. No class is defined by
an expected Ext value or a new ring/resolution foundation.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open CochainComplex CochainComplex.HomComplex ModuleCat.RegularElement
open MathlibExtTest.RegularPrincipalResolutionZModFour
open MathlibExtTest.SpecifiedResolutionSignedZModFour
open MathlibExtTest.SpecifiedInjectiveSignedZModFour

namespace MathlibExtTest.MixedResolutionNoninvertibleZModFour

def mixedOneCocycle (I : InjectiveResolution M) := zOne.postcomp I.ι'
def mixedTwoCocycle (I : InjectiveResolution M) := zTwo.postcomp I.ι'
def mixedNegativeCocycle (I : InjectiveResolution M) := (-zOne).postcomp I.ι'

def mixedOne (I : InjectiveResolution M) := CohomologyClass.mk (mixedOneCocycle I)
def mixedTwo (I : InjectiveResolution M) := CohomologyClass.mk (mixedTwoCocycle I)
def mixedNegative (I : InjectiveResolution M) := CohomologyClass.mk (mixedNegativeCocycle I)

def canonicalOne (I : InjectiveResolution M) :=
  CohomologyClass.mk ((mixedOneCocycle I).precomp canonicalToChosen.hom')
def canonicalTwo (I : InjectiveResolution M) :=
  CohomologyClass.mk ((mixedTwoCocycle I).precomp canonicalToChosen.hom')

def coefficientMap (I J : InjectiveResolution M) :=
  (CohomologyClass.postcompMap (iTwoLift I J).hom' :
    CohomologyClass Q.cochainComplex I.cochainComplex 1 →+
      CohomologyClass Q.cochainComplex J.cochainComplex 1)

def canonicalCoefficientMap (I J : InjectiveResolution M) :=
  (CohomologyClass.postcompMap (iTwoLift I J).hom' :
    CohomologyClass P.cochainComplex I.cochainComplex 1 →+
      CohomologyClass P.cochainComplex J.cochainComplex 1)

def changeModelAndCoefficient (I J : InjectiveResolution M) :=
  (canonicalCoefficientMap I J).comp
    (CohomologyClass.precompMap canonicalToChosen.hom')

def presentationMap (I : InjectiveResolution M) :=
  (CohomologyClass.precompMap qTwoLift.hom' :
    CohomologyClass Q.cochainComplex I.cochainComplex 1 →+
      CohomologyClass Q.cochainComplex I.cochainComplex 1)

abbrev coefficientProjective : ProjectiveResolution M := CategoryTheory.projectiveResolution M

def mixedCoefficient := ProjectiveResolution.mixedMapClass coefficientProjective nativeI twoM
def mixedUnit := ProjectiveResolution.mixedMapClass coefficientProjective nativeI (𝟙 M)
def coefficientProductOne := ProjectiveResolution.mixedCohomologyComp Q nativeI
  coefficientProjective nativeI 1 0 1 (add_zero 1) (mixedOne nativeI) mixedCoefficient
def coefficientProductTwo := ProjectiveResolution.mixedCohomologyComp Q nativeI
  coefficientProjective nativeI 1 0 1 (add_zero 1) (mixedTwo nativeI) mixedCoefficient
def unitProduct := ProjectiveResolution.mixedCohomologyComp Q nativeI
  coefficientProjective nativeI 1 0 1 (add_zero 1) (mixedOne nativeI) mixedUnit

theorem mixedOne_projective_augmentation (I : InjectiveResolution M) :
    mixedOne I = CohomologyClass.postcompMap I.ι' cOne := rfl

theorem mixedTwo_projective_augmentation (I : InjectiveResolution M) :
    mixedTwo I = CohomologyClass.postcompMap I.ι' cTwo := rfl

theorem mixedOne_read (I : InjectiveResolution M) :
    ProjectiveResolution.mixedExtClass Q I 1 (mixedOne I) = eOne :=
  ProjectiveResolution.mixedExtClass_projective_cocycle Q I 1 zOne

theorem mixedTwo_read (I : InjectiveResolution M) :
    ProjectiveResolution.mixedExtClass Q I 1 (mixedTwo I) = eTwo :=
  ProjectiveResolution.mixedExtClass_projective_cocycle Q I 1 zTwo

theorem mixedNegative_read (I : InjectiveResolution M) :
    ProjectiveResolution.mixedExtClass Q I 1 (mixedNegative I) = eNegative :=
  ProjectiveResolution.mixedExtClass_projective_cocycle Q I 1 (-zOne)

theorem mixedOne_ne_zero (I : InjectiveResolution M) : mixedOne I ≠ 0 := by
  intro h
  apply eOne_ne_zero
  rw [← mixedOne_read I, h, map_zero]

theorem mixedTwo_ne_zero (I : InjectiveResolution M) : mixedTwo I ≠ 0 := by
  intro h
  apply eTwo_ne_zero
  rw [← mixedTwo_read I, h, map_zero]

theorem mixedNegative_ne_zero (I : InjectiveResolution M) : mixedNegative I ≠ 0 := by
  intro h
  apply eNegative_ne_zero
  rw [← mixedNegative_read I, h, map_zero]

theorem mixedNegative_ne_positive (I : InjectiveResolution M) : mixedNegative I ≠ mixedOne I := by
  intro h
  apply eNegative_ne_eOne
  rw [← mixedNegative_read I, ← mixedOne_read I, h]

theorem coefficient_one_to_two (I J : InjectiveResolution M) :
    coefficientMap I J (mixedOne I) = mixedTwo J := by
  apply ProjectiveResolution.mixedExtClass_injective Q J 1
  change ProjectiveResolution.mixedExtClass Q J 1
    (CohomologyClass.postcompMap (iTwoLift I J).hom' (mixedOne I)) = _
  rw [ProjectiveResolution.mixedExtClass_postcomp Q I 1 J twoM
    (iTwoLift I J).hom' (iTwoLift I J).ι'_comp_hom', mixedOne_read, mixedTwo_read,
    eOne_coefficient]

theorem coefficient_two_to_zero (I J : InjectiveResolution M) :
    coefficientMap I J (mixedTwo I) = 0 := by
  apply ProjectiveResolution.mixedExtClass_injective Q J 1
  change ProjectiveResolution.mixedExtClass Q J 1
    (CohomologyClass.postcompMap (iTwoLift I J).hom' (mixedTwo I)) = _
  rw [ProjectiveResolution.mixedExtClass_postcomp Q I 1 J twoM
    (iTwoLift I J).hom' (iTwoLift I J).ι'_comp_hom', mixedTwo_read,
    eTwo_coefficient_zero, map_zero]

theorem coefficient_negative_to_negative_two (I J : InjectiveResolution M) :
    coefficientMap I J (mixedNegative I) = -mixedTwo J := by
  apply ProjectiveResolution.mixedExtClass_injective Q J 1
  change ProjectiveResolution.mixedExtClass Q J 1
    (CohomologyClass.postcompMap (iTwoLift I J).hom' (mixedNegative I)) = _
  rw [ProjectiveResolution.mixedExtClass_postcomp Q I 1 J twoM
    (iTwoLift I J).hom' (iTwoLift I J).ι'_comp_hom', mixedNegative_read, map_neg,
    mixedTwo_read, eNegative_coefficient]

theorem coefficient_map_not_injective :
    ¬ Function.Injective (coefficientMap nativeI nativeI) := by
  intro h
  apply mixedTwo_ne_zero nativeI
  apply h
  rw [coefficient_two_to_zero, map_zero]

theorem coefficient_arrow_not_iso : ¬ IsIso twoM := by
  intro h
  letI : IsIso twoM := h
  have hi := (ModuleCat.mono_iff_injective twoM).1 (inferInstance : Mono twoM)
  have hn : (2 : k) ≠ 0 := by decide
  apply hn
  apply hi
  change twoM.hom (2 : k) = twoM.hom (0 : k)
  rw [twoM_two, map_zero]

theorem coefficient_resolution_chain_map_not_iso :
    ¬ IsIso (iTwoLift nativeI nativeI).hom' := by
  intro h
  letI : IsIso (iTwoLift nativeI nativeI).hom' := h
  apply coefficient_map_not_injective
  exact (CohomologyClass.postcompMap_bijective_of_isKProjective
    (F := Q.cochainComplex) 1 (iTwoLift nativeI nativeI).hom').injective

theorem canonical_one_class (I : InjectiveResolution M) :
    CohomologyClass.precompMap canonicalToChosen.hom' (mixedOne I) = canonicalOne I := rfl

theorem canonical_two_class (I : InjectiveResolution M) :
    CohomologyClass.precompMap canonicalToChosen.hom' (mixedTwo I) = canonicalTwo I := rfl

theorem canonical_one_read (I : InjectiveResolution M) :
    ProjectiveResolution.mixedExtClass P I 1 (canonicalOne I) = eOne := by
  rw [← canonical_one_class, ProjectiveResolution.mixedExtClass_precomp Q I 1 P
    (𝟙 _) canonicalToChosen.hom' canonicalToChosen.hom'_comp_π',
    mixedOne_read, Ext.mk₀_id_comp]

theorem canonical_two_read (I : InjectiveResolution M) :
    ProjectiveResolution.mixedExtClass P I 1 (canonicalTwo I) = eTwo := by
  rw [← canonical_two_class, ProjectiveResolution.mixedExtClass_precomp Q I 1 P
    (𝟙 _) canonicalToChosen.hom' canonicalToChosen.hom'_comp_π',
    mixedTwo_read, Ext.mk₀_id_comp]

theorem canonical_two_ne_zero (I : InjectiveResolution M) : canonicalTwo I ≠ 0 := by
  intro h
  apply eTwo_ne_zero
  rw [← canonical_two_read I, h, map_zero]

theorem canonical_coefficient_two_to_zero (I J : InjectiveResolution M) :
    canonicalCoefficientMap I J (canonicalTwo I) = 0 := by
  apply ProjectiveResolution.mixedExtClass_injective P J 1
  change ProjectiveResolution.mixedExtClass P J 1
    (CohomologyClass.postcompMap (iTwoLift I J).hom' (canonicalTwo I)) = _
  rw [ProjectiveResolution.mixedExtClass_postcomp P I 1 J twoM
    (iTwoLift I J).hom' (iTwoLift I J).ι'_comp_hom', canonical_two_read,
    eTwo_coefficient_zero, map_zero]

theorem actual_change_model_and_coefficient (I J : InjectiveResolution M) :
    changeModelAndCoefficient I J (mixedOne I) = canonicalTwo J := by
  apply ProjectiveResolution.mixedExtClass_injective P J 1
  change ProjectiveResolution.mixedExtClass P J 1
    (CohomologyClass.postcompMap (iTwoLift I J).hom'
      (CohomologyClass.precompMap canonicalToChosen.hom' (mixedOne I))) = _
  rw [ProjectiveResolution.mixedExtClass_precomp_postcomp Q I 1 P J (𝟙 _) twoM
    canonicalToChosen.hom' canonicalToChosen.hom'_comp_π'
    (iTwoLift I J).hom' (iTwoLift I J).ι'_comp_hom',
    mixedOne_read, Ext.mk₀_id_comp, canonical_two_read, eOne_coefficient]

theorem actual_change_model_and_coefficient_nonzero (I J : InjectiveResolution M) :
    changeModelAndCoefficient I J (mixedOne I) ≠ 0 := by
  rw [actual_change_model_and_coefficient]
  exact canonical_two_ne_zero J

theorem actual_change_model_next_coefficient_zero (I J K : InjectiveResolution M) :
    canonicalCoefficientMap J K (changeModelAndCoefficient I J (mixedOne I)) = 0 := by
  rw [actual_change_model_and_coefficient, canonical_coefficient_two_to_zero]

theorem change_model_and_coefficient_not_injective :
    ¬ Function.Injective (changeModelAndCoefficient nativeI nativeI) := by
  intro h
  apply mixedTwo_ne_zero nativeI
  apply h
  change canonicalCoefficientMap nativeI nativeI
      (CohomologyClass.precompMap canonicalToChosen.hom' (mixedTwo nativeI)) =
    changeModelAndCoefficient nativeI nativeI 0
  rw [canonical_two_class, canonical_coefficient_two_to_zero, map_zero]

theorem presentation_one_to_two (I : InjectiveResolution M) :
    presentationMap I (mixedOne I) = mixedTwo I := by
  apply ProjectiveResolution.mixedExtClass_injective Q I 1
  change ProjectiveResolution.mixedExtClass Q I 1
    (CohomologyClass.precompMap qTwoLift.hom' (mixedOne I)) = _
  rw [ProjectiveResolution.mixedExtClass_precomp Q I 1 Q qTwo
    qTwoLift.hom' qTwoLift.hom'_comp_π', mixedOne_read, mixedTwo_read, presentation_positive]

theorem presentation_two_to_zero (I : InjectiveResolution M) :
    presentationMap I (mixedTwo I) = 0 := by
  apply ProjectiveResolution.mixedExtClass_injective Q I 1
  change ProjectiveResolution.mixedExtClass Q I 1
    (CohomologyClass.precompMap qTwoLift.hom' (mixedTwo I)) = _
  rw [ProjectiveResolution.mixedExtClass_precomp Q I 1 Q qTwo
    qTwoLift.hom' qTwoLift.hom'_comp_π', mixedTwo_read, map_zero]
  rw [← eOne_coefficient, ← Ext.comp_assoc_of_third_deg_zero, presentation_positive,
    eTwo_coefficient_zero]

theorem presentation_map_not_injective : ¬ Function.Injective (presentationMap nativeI) := by
  intro h
  apply mixedTwo_ne_zero nativeI
  apply h
  rw [presentation_two_to_zero, map_zero]

theorem original_coefficient_not_mono : ¬ Mono twoM := by
  intro h
  have hi := (ModuleCat.mono_iff_injective twoM).1 h
  have hn : (2 : k) ≠ 0 := by decide
  apply hn
  apply hi
  change twoM.hom (2 : k) = twoM.hom (0 : k)
  rw [twoM_two, map_zero]

theorem mixedCoefficient_read :
    ProjectiveResolution.mixedExtClass coefficientProjective nativeI 0 mixedCoefficient =
      Ext.mk₀ twoM :=
  ProjectiveResolution.mixedMapClass_ext_read coefficientProjective nativeI twoM

theorem mixedUnit_read :
    ProjectiveResolution.mixedExtClass coefficientProjective nativeI 0 mixedUnit = Ext.mk₀ (𝟙 M) :=
  ProjectiveResolution.mixedMapClass_ext_read coefficientProjective nativeI (𝟙 M)

theorem coefficientProductOne_read :
    ProjectiveResolution.mixedExtClass Q nativeI 1 coefficientProductOne = eTwo := by
  change ProjectiveResolution.mixedExtClass Q nativeI 1
    (ProjectiveResolution.mixedCohomologyComp Q nativeI coefficientProjective nativeI
      1 0 1 (add_zero 1) (mixedOne nativeI) mixedCoefficient) = _
  rw [ProjectiveResolution.mixedCohomologyComp_ext_read, mixedOne_read,
    mixedCoefficient_read, eOne_coefficient]

theorem coefficientProductTwo_read :
    ProjectiveResolution.mixedExtClass Q nativeI 1 coefficientProductTwo = 0 := by
  change ProjectiveResolution.mixedExtClass Q nativeI 1
    (ProjectiveResolution.mixedCohomologyComp Q nativeI coefficientProjective nativeI
      1 0 1 (add_zero 1) (mixedTwo nativeI) mixedCoefficient) = _
  rw [ProjectiveResolution.mixedCohomologyComp_ext_read, mixedTwo_read,
    mixedCoefficient_read, eTwo_coefficient_zero]

theorem coefficientProductOne_eq_original_two : coefficientProductOne = mixedTwo nativeI := by
  apply ProjectiveResolution.mixedExtClass_injective Q nativeI 1
  rw [coefficientProductOne_read, mixedTwo_read]

theorem coefficientProductOne_ne_zero : coefficientProductOne ≠ 0 := by
  rw [coefficientProductOne_eq_original_two]
  exact mixedTwo_ne_zero nativeI

theorem coefficientProductTwo_zero : coefficientProductTwo = 0 := by
  apply ProjectiveResolution.mixedExtClass_injective Q nativeI 1
  rw [coefficientProductTwo_read, map_zero]

theorem actual_unit_product : unitProduct = mixedOne nativeI :=
  ProjectiveResolution.mixedCohomologyComp_map_id_right Q nativeI coefficientProjective 1
    (mixedOne nativeI)

theorem actual_unit_product_nonzero : unitProduct ≠ 0 := by
  rw [actual_unit_product]
  exact mixedOne_ne_zero nativeI

theorem mixed_positive_degree_one_product_zero (b : Ext M M 1) :
    (ProjectiveResolution.mixedExtClass Q nativeI 1 (mixedOne nativeI)).comp b rfl = 0 := by
  rw [mixedOne_read]
  exact positive_degree_one_cup_zero b

end MathlibExtTest.MixedResolutionNoninvertibleZModFour
