/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.InjectiveModelNaturality
public import MathlibExt.CategoryTheory.Abelian.Ext.ProjectiveInjectiveNaturality
public import MathlibExt.CategoryTheory.Abelian.Ext.ResolvedCohomologyQuasiIso
public import MathlibExtTest.CategoryTheory.Abelian.Ext.SpecifiedResolutionSignedZModFourTests
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.CategoryTheory.Abelian.Injective.Resolution

/-!
# Actual supplied injective readers of the nonflat signed ZMod(4)[X] class

The published ring, evaluation coefficient and specified projective model
remain the data. Every supplied injective resolution of the same coefficient
has an actual original degree-one ExtMk arrow for the nonzero positive class.
The negative cocycle gives its distinct negative class in characteristic four.

Native coefficient and identity descents, the original scalar-two presentation
map, and actual injective-model cups retain the same one-to-two-to-zero maps.
The mixed projective/injective augmentation class is nonzero. A final caller
uses the native chosen injective resolution; no new ring or resolution
construction and no expected comparison equality is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open CochainComplex CochainComplex.HomComplex ModuleCat.RegularElement
open MathlibExtTest.RegularPrincipalResolutionZModFour
open MathlibExtTest.PrincipalLeftTorExtCocycleZModFour
open MathlibExtTest.SpecifiedResolutionSignedZModFour

namespace MathlibExtTest.SpecifiedInjectiveSignedZModFour

def iOneClass (I : InjectiveResolution M) := I.extEquivCohomologyClass eOne
def iTwoClass (I : InjectiveResolution M) := I.extEquivCohomologyClass eTwo

def iOneCocycle (I : InjectiveResolution M) :
    Cocycle ((singleFunctor (ModuleCat.{0} Rᵐᵒᵖ) 0).obj (quotient.{0, 0} R Polynomial.X))
      I.cochainComplex 1 := Classical.choose (iOneClass I).mk_surjective

theorem iOneCocycle_class (I : InjectiveResolution M) :
    CohomologyClass.mk (iOneCocycle I) = iOneClass I :=
  Classical.choose_spec (iOneClass I).mk_surjective

def iOneArrow (I : InjectiveResolution M) := InjectiveResolution.singleCocycleArrow I 1 (iOneCocycle I)

theorem iOneArrow_closed (I : InjectiveResolution M) :
    iOneArrow I ≫ I.cocomplex.d 1 2 = 0 :=
  InjectiveResolution.singleCocycleArrow_closed I 1 (iOneCocycle I)

def iOneExt (I : InjectiveResolution M) : Ext (quotient.{0, 0} R Polynomial.X) M 1 :=
  I.extMk (iOneArrow I) 2 rfl (iOneArrow_closed I)

theorem iOneExt_eq (I : InjectiveResolution M) : iOneExt I = eOne := by
  change I.extMk (InjectiveResolution.singleCocycleArrow I 1 (iOneCocycle I)) 2 rfl _ = eOne
  rw [InjectiveResolution.extMk_singleCocycle_eq, iOneCocycle_class]
  exact I.extEquivCohomologyClass.symm_apply_apply eOne

theorem iOneClass_ne_zero (I : InjectiveResolution M) : iOneClass I ≠ 0 := by
  intro h
  apply eOne_ne_zero
  have h' := congrArg I.extEquivCohomologyClass.symm h
  simpa only [iOneClass, Equiv.symm_apply_apply,
    InjectiveResolution.extEquivCohomologyClass_symm_zero] using h'

theorem iTwoClass_ne_zero (I : InjectiveResolution M) : iTwoClass I ≠ 0 := by
  intro h
  apply eTwo_ne_zero
  have h' := congrArg I.extEquivCohomologyClass.symm h
  simpa only [iTwoClass, Equiv.symm_apply_apply,
    InjectiveResolution.extEquivCohomologyClass_symm_zero] using h'

theorem iOneArrow_ne_zero (I : InjectiveResolution M) : iOneArrow I ≠ 0 := by
  intro h
  apply eOne_ne_zero
  rw [← iOneExt_eq I]
  change I.extMk (iOneArrow I) 2 rfl _ = 0
  rw [h, InjectiveResolution.extMk_zero]

def iNegativeExt (I : InjectiveResolution M) : Ext (quotient.{0, 0} R Polynomial.X) M 1 :=
  I.extMk (InjectiveResolution.singleCocycleArrow I 1 (-iOneCocycle I)) 2 rfl
    (InjectiveResolution.singleCocycleArrow_closed I 1 _)

theorem iNegativeExt_sign (I : InjectiveResolution M) : iNegativeExt I = -iOneExt I := by
  simp only [iNegativeExt, iOneExt, iOneArrow, InjectiveResolution.extMk_singleCocycle_eq,
    CohomologyClass.mk_neg, InjectiveResolution.extEquivCohomologyClass_symm_neg]

theorem iNegativeExt_eq (I : InjectiveResolution M) : iNegativeExt I = eNegative := by
  rw [iNegativeExt_sign, iOneExt_eq, eNegative_sign]

theorem iNegativeExt_ne_zero (I : InjectiveResolution M) : iNegativeExt I ≠ 0 := by
  rw [iNegativeExt_eq]
  exact eNegative_ne_zero

theorem iNegativeExt_ne_positive (I : InjectiveResolution M) : iNegativeExt I ≠ iOneExt I := by
  rw [iNegativeExt_eq, iOneExt_eq]
  exact eNegative_ne_eOne

/-- The actual published evaluation coefficient remains nonflat. -/
theorem original_coefficient_not_flat : ¬ Module.Flat Rᵐᵒᵖ k := right_coefficient_not_flat

def iTwoLift (I J : InjectiveResolution M) : InjectiveResolution.Hom I J twoM where
  hom := InjectiveResolution.desc twoM J I
  ι_f_zero_comp_hom_f_zero := by
    simpa only [CochainComplex.single₀_map_f_zero] using
      InjectiveResolution.desc_commutes_zero twoM J I

def iIdentityLift (I J : InjectiveResolution M) : InjectiveResolution.Hom I J (𝟙 M) where
  hom := InjectiveResolution.desc (𝟙 M) J I
  ι_f_zero_comp_hom_f_zero := by
    simpa only [CochainComplex.single₀_map_f_zero] using
      InjectiveResolution.desc_commutes_zero (𝟙 M) J I

theorem iOne_coefficient_class (I J : InjectiveResolution M) :
    CohomologyClass.postcompMap (iTwoLift I J).hom' (iOneClass I) = iTwoClass J := by
  rw [iOneClass, iTwoClass, InjectiveResolution.extEquivCohomologyClass_postcomp, eOne_coefficient]

theorem eTwo_coefficient_zero : eTwo.comp (Ext.mk₀ twoM) (add_zero 1) = 0 := by
  have h := ProjectiveResolution.extEquivCohomologyClass_symm_postcomp Q 1 twoM cTwo
  rw [← CohomologyClass.comp_ofHom_right, coefficient_cup_twice_zero] at h
  have hTwo : Q.extEquivCohomologyClass.symm cTwo = eTwo :=
    (ProjectiveResolution.extMk_singleCocycle_eq Q 1 zTwo).symm
  simpa only [ProjectiveResolution.extEquivCohomologyClass_symm_zero, hTwo] using h.symm

theorem iTwo_coefficient_class_zero (I J : InjectiveResolution M) :
    CohomologyClass.postcompMap (iTwoLift I J).hom' (iTwoClass I) = 0 := by
  rw [iTwoClass, InjectiveResolution.extEquivCohomologyClass_postcomp, eTwo_coefficient_zero,
    InjectiveResolution.extEquivCohomologyClass_zero]

theorem iNegative_coefficient_class (I J : InjectiveResolution M) :
    CohomologyClass.postcompMap (iTwoLift I J).hom' (-iOneClass I) = -iTwoClass J := by
  rw [map_neg, iOne_coefficient_class]

theorem iOne_coefficient_native_ExtMk (I J : InjectiveResolution M) :
    J.extMk (InjectiveResolution.singleCocycleArrow J 1
      ((iOneCocycle I).postcomp (iTwoLift I J).hom')) 2 rfl
      (InjectiveResolution.singleCocycleArrow_closed J 1 _) = eTwo := by
  rw [InjectiveResolution.extMk_singleCocycle_postcomp]
  change (iOneExt I).comp (Ext.mk₀ twoM) (add_zero 1) = eTwo
  rw [iOneExt_eq, eOne_coefficient]

theorem iNegative_coefficient_native_ExtMk (I J : InjectiveResolution M) :
    J.extMk (InjectiveResolution.singleCocycleArrow J 1
      ((-iOneCocycle I).postcomp (iTwoLift I J).hom')) 2 rfl
      (InjectiveResolution.singleCocycleArrow_closed J 1 _) = -eTwo := by
  rw [InjectiveResolution.extMk_singleCocycle_postcomp]
  change (iNegativeExt I).comp (Ext.mk₀ twoM) (add_zero 1) = -eTwo
  rw [iNegativeExt_eq, eNegative_coefficient]

theorem iOne_identity_class (I J : InjectiveResolution M) :
    CohomologyClass.postcompMap (iIdentityLift I J).hom' (iOneClass I) = iOneClass J := by
  simpa only [iOneClass, Ext.comp_mk₀_id] using
    InjectiveResolution.extEquivCohomologyClass_postcomp (iIdentityLift I J) eOne

theorem iOne_identity_native_ExtMk (I J : InjectiveResolution M) :
    J.extMk (InjectiveResolution.singleCocycleArrow J 1
      ((iOneCocycle I).postcomp (iIdentityLift I J).hom')) 2 rfl
      (InjectiveResolution.singleCocycleArrow_closed J 1 _) = eOne := by
  rw [InjectiveResolution.extMk_singleCocycle_postcomp]
  change (iOneExt I).comp (Ext.mk₀ (𝟙 M)) (add_zero 1) = eOne
  rw [Ext.comp_mk₀_id, iOneExt_eq]

theorem iOne_presentation_class (I : InjectiveResolution M) :
    CohomologyClass.precompMap ((singleFunctor (ModuleCat.{0} Rᵐᵒᵖ) 0).map qTwo)
      (iOneClass I) = iTwoClass I := by
  rw [iOneClass, iTwoClass, InjectiveResolution.extEquivCohomologyClass_precomp, presentation_positive]

theorem iOne_presentation_native_ExtMk (I : InjectiveResolution M) :
    I.extMk (InjectiveResolution.singleCocycleArrow I 1 ((iOneCocycle I).precomp
      ((singleFunctor (ModuleCat.{0} Rᵐᵒᵖ) 0).map qTwo))) 2 rfl
      (InjectiveResolution.singleCocycleArrow_closed I 1 _) = eTwo := by
  rw [InjectiveResolution.extMk_singleCocycle_precomp]
  change (Ext.mk₀ qTwo).comp (iOneExt I) (zero_add 1) = eTwo
  rw [iOneExt_eq, presentation_positive]

theorem iNegative_presentation_native_ExtMk (I : InjectiveResolution M) :
    I.extMk (InjectiveResolution.singleCocycleArrow I 1 ((-iOneCocycle I).precomp
      ((singleFunctor (ModuleCat.{0} Rᵐᵒᵖ) 0).map qTwo))) 2 rfl
      (InjectiveResolution.singleCocycleArrow_closed I 1 _) = -eTwo := by
  rw [InjectiveResolution.extMk_singleCocycle_precomp]
  change (Ext.mk₀ qTwo).comp (iNegativeExt I) (zero_add 1) = -eTwo
  rw [iNegativeExt_sign, iOneExt_eq, Ext.comp_neg, presentation_positive]

def iUnit (I : InjectiveResolution M) :=
  CohomologyClass.mk (Cocycle.ofHom (iIdentityLift I I).hom')
def iCoefficient (I J : InjectiveResolution M) :=
  CohomologyClass.mk (Cocycle.ofHom (iTwoLift I J).hom')

theorem iUnit_cup (I : InjectiveResolution M) :
    CohomologyClass.comp (iOneClass I) (iUnit I) (add_zero 1) = iOneClass I := by
  rw [iUnit, CohomologyClass.comp_ofHom_right, iOne_identity_class]

theorem iCoefficient_cup (I J : InjectiveResolution M) :
    CohomologyClass.comp (iOneClass I) (iCoefficient I J) (add_zero 1) = iTwoClass J := by
  rw [iCoefficient, CohomologyClass.comp_ofHom_right, iOne_coefficient_class]

theorem iUnit_model_reader (I : InjectiveResolution M) :
    InjectiveResolution.modelExtClass I I 0 (iUnit I) = Ext.mk₀ (𝟙 M) :=
  InjectiveResolution.modelExtClass_ofHom I I (iIdentityLift I I)

theorem iCoefficient_model_reader (I J : InjectiveResolution M) :
    InjectiveResolution.modelExtClass I J 0 (iCoefficient I J) = Ext.mk₀ twoM :=
  InjectiveResolution.modelExtClass_ofHom I J (iTwoLift I J)

theorem iUnit_native_product (I : InjectiveResolution M) :
    (iOneExt I).comp (InjectiveResolution.modelExtClass I I 0 (iUnit I)) (add_zero 1) = eOne := by
  rw [iUnit_model_reader, Ext.comp_mk₀_id, iOneExt_eq]

theorem iCoefficient_native_product (I J : InjectiveResolution M) :
    (iOneExt I).comp (InjectiveResolution.modelExtClass I J 0 (iCoefficient I J)) (add_zero 1) =
      eTwo := by
  rw [iCoefficient_model_reader, iOneExt_eq, eOne_coefficient]

theorem iCoefficient_native_product_nonzero (I J : InjectiveResolution M) :
    (iOneExt I).comp (InjectiveResolution.modelExtClass I J 0 (iCoefficient I J)) (add_zero 1) ≠
      0 := by
  rw [iCoefficient_native_product]
  exact eTwo_ne_zero

theorem iPositive_degree_one_product_zero (I : InjectiveResolution M) (b : Ext M M 1) :
    (iOneExt I).comp b rfl = 0 := by
  rw [iOneExt_eq]
  exact positive_degree_one_cup_zero b

theorem original_projective_class : Q.extEquivCohomologyClass eOne = cOne :=
  ProjectiveResolution.extEquivCohomologyClass_extMk_singleCocycle Q 1 zOne

theorem actual_mixed_comparison (I : InjectiveResolution M) :
    Q.cohomologyToInjective I 1 cOne = iOneClass I := by
  rw [← original_projective_class]
  change I.extEquivCohomologyClass
      (Q.extEquivCohomologyClass.symm (Q.extEquivCohomologyClass eOne)) =
        I.extEquivCohomologyClass eOne
  rw [Equiv.symm_apply_apply]

theorem actual_mixed_augmentations (I : InjectiveResolution M) :
    CohomologyClass.postcompMap I.ι' cOne = CohomologyClass.precompMap Q.π' (iOneClass I) := by
  rw [← actual_mixed_comparison I]
  exact ProjectiveResolution.cohomologyToInjective_augmentations Q I 1 cOne

theorem actual_mixed_class_nonzero (I : InjectiveResolution M) :
    CohomologyClass.postcompMap I.ι' cOne ≠ 0 := by
  intro h
  rw [actual_mixed_augmentations] at h
  apply iOneClass_ne_zero I
  apply (CohomologyClass.precompMap_bijective_of_isKInjective 1 Q.π').injective
  simpa only [map_zero] using h

abbrev nativeI : InjectiveResolution M := CategoryTheory.injectiveResolution M

theorem actual_native_original_arrow_nonzero : iOneArrow nativeI ≠ 0 := iOneArrow_ne_zero nativeI

theorem actual_native_two_stage :
    CohomologyClass.postcompMap (iTwoLift nativeI nativeI).hom' (iOneClass nativeI) =
      iTwoClass nativeI ∧ iTwoClass nativeI ≠ 0 ∧
    CohomologyClass.postcompMap (iTwoLift nativeI nativeI).hom' (iTwoClass nativeI) = 0 :=
  ⟨iOne_coefficient_class nativeI nativeI, iTwoClass_ne_zero nativeI,
    iTwo_coefficient_class_zero nativeI nativeI⟩

end MathlibExtTest.SpecifiedInjectiveSignedZModFour
