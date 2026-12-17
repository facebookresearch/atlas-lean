/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.PrincipalLeftTorUniverses
public import MathlibExt.Algebra.Category.ModuleCat.RegularPrincipalExtCocycleNaturality
public import MathlibExtTest.Algebra.Category.ModuleCat.RegularPrincipalResolutionZModFourTests
import Mathlib.Tactic

/-!
# Nonflat right coefficients and visible principal Ext signs over ZMod(4)[X]

The original polynomial ring, evaluation module and native chosen models
are retained. The right coefficient is explicitly nonflat. Its first left
Tor has nonzero classes of one and two in canonical and chosen models;
the native coefficient-two transformation sends one to two and then to zero.
The actual presentation-two map has the same nonzero/zero successive images,
and the native universe-one lift retains the original nonzero reader.

Actual identity lifts give explicit negative-coefficient right and left
Ext cocycles. Their original readers retain one and their coefficient maps
retain two. The canonical raw `extMk` of one is the negative positive class,
and is unequal to that class: nonzero class two detects the sign in characteristic four.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits MulOpposite
open ModuleCat.RegularElement CochainComplex.HomComplex
open MathlibExtTest.RegularPrincipalResolutionZModFour

namespace MathlibExtTest.PrincipalLeftTorExtCocycleZModFour

theorem right_X_smul_zero (m : M) : op (Polynomial.X : R) • m = 0 :=
  congrArg (fun f : M →+ M => f m) right_action_X_zero

/-- Native flatness would make the regular scalar X injective on this nonzero right coefficient. -/
theorem right_coefficient_not_flat : ¬ Module.Flat Rᵐᵒᵖ k := by
  intro h
  letI : Module.Flat Rᵐᵒᵖ k := h
  have hr : IsRegular (op (Polynomial.X : R)) :=
    ⟨isLeftRegular_op.2 X_rightRegular, isRightRegular_op.2 X_leftRegular⟩
  have hi := Module.Flat.isSMulRegular_of_isRegular (M := k) hr
  have he : op (Polynomial.X : R) • (1 : k) = op (Polynomial.X : R) • (0 : k) :=
    (right_X_smul_zero 1).trans (smul_zero (op (Polynomial.X : R))).symm
  exact one_ne_zero (hi he)

abbrev PLeft : ProjectiveResolution (leftQuotient.{0, 0} R Polynomial.X) :=
  ProjectiveResolution.ofPresentation (leftSequence R Polynomial.X)
    (leftSequence_shortExact R Polynomial.X X_rightRegular)

/-- The actual native identity lift from the left presentation to the original chosen model. -/
def leftCanonicalToChosen : ProjectiveResolution.Hom PLeft L (𝟙 _) where
  hom := ProjectiveResolution.lift (𝟙 _) PLeft L
  hom_f_zero_comp_π_f_zero := by
    simpa only [ChainComplex.single₀_map_f_zero] using
      ProjectiveResolution.lift_commutes_zero (𝟙 _) PLeft L

/-- The actual native reverse lift giving an explicit right Ext cocycle in the chosen model. -/
def rightChosenToCanonical : ProjectiveResolution.Hom Q P (𝟙 _) where
  hom := ProjectiveResolution.lift (𝟙 _) Q P
  hom_f_zero_comp_π_f_zero := by
    simpa only [ChainComplex.single₀_map_f_zero] using
      ProjectiveResolution.lift_commutes_zero (𝟙 _) Q P

/-- The actual native reverse lift giving an explicit left Ext cocycle in the chosen model. -/
def leftChosenToCanonical : ProjectiveResolution.Hom L PLeft (𝟙 _) where
  hom := ProjectiveResolution.lift (𝟙 _) L PLeft
  hom_f_zero_comp_π_f_zero := by
    simpa only [ChainComplex.single₀_map_f_zero] using
      ProjectiveResolution.lift_commutes_zero (𝟙 _) L PLeft

def leftTorCanonical := leftTorResolutionClass R M Polynomial.X X_rightRegular PLeft
  (1 : k) (right_X_smul_zero 1)

def leftTorChosen := leftTorResolutionClass R M Polynomial.X X_rightRegular L
  (1 : k) (right_X_smul_zero 1)

def leftTorChosenTwo := leftTorResolutionClass R M Polynomial.X X_rightRegular L
  (2 : k) (right_X_smul_zero 2)

theorem leftTorChosen_read : (leftTorResolutionOneIso R M Polynomial.X X_rightRegular L).hom
    leftTorChosen = ⟨(1 : k), right_X_smul_zero 1⟩ :=
  leftTorResolutionClass_read R M Polynomial.X X_rightRegular L (1 : k) (right_X_smul_zero 1)

theorem leftTorChosen_ne_zero : leftTorChosen ≠ 0 :=
  leftTorResolutionClass_ne_zero R M Polynomial.X X_rightRegular L (1 : k)
    (right_X_smul_zero 1) one_ne_zero

theorem leftTorChosenTwo_ne_zero : leftTorChosenTwo ≠ 0 :=
  leftTorResolutionClass_ne_zero R M Polynomial.X X_rightRegular L (2 : k)
    (right_X_smul_zero 2) (by decide)

theorem actual_left_tensor_comparison :
    resolutionHomologyMap ((ModuleCat.BalancedTensor.groupBifunctor R).obj M) PLeft L
        leftCanonicalToChosen.hom 1 leftTorCanonical = leftTorChosen :=
  leftTorResolutionMap_identity_class R M Polynomial.X X_rightRegular PLeft L
    leftCanonicalToChosen (1 : k) (right_X_smul_zero 1)

theorem leftTorCanonical_ne_zero : leftTorCanonical ≠ 0 := by
  intro h
  apply leftTorChosen_ne_zero
  rw [← actual_left_tensor_comparison, h, map_zero]

theorem actual_left_tensor_coefficient :
    HomologicalComplex.homologyMap
      ((NatTrans.mapHomologicalComplex ((ModuleCat.BalancedTensor.groupBifunctor R).map twoM)
        (.down ℕ)).app L.complex) 1 leftTorChosen = leftTorChosenTwo := by
  apply (AddCommGrpCat.mono_iff_injective
    (leftTorResolutionOneIso R M Polynomial.X X_rightRegular L).hom).1 (by infer_instance)
  have h := ConcreteCategory.congr_hom
    (leftTorResolutionOneIso_coefficient R M Polynomial.X X_rightRegular L twoM) leftTorChosen
  simpa only [leftTorChosen, leftTorChosenTwo, AddCommGrpCat.comp_apply,
    leftTorResolutionClass_read, annihilatorMap, twoM_one] using h

theorem actual_left_tensor_two_twice_zero :
    HomologicalComplex.homologyMap
      ((NatTrans.mapHomologicalComplex ((ModuleCat.BalancedTensor.groupBifunctor R).map twoM)
        (.down ℕ)).app L.complex) 1 leftTorChosenTwo = 0 := by
  apply (AddCommGrpCat.mono_iff_injective
    (leftTorResolutionOneIso R M Polynomial.X X_rightRegular L).hom).1 (by infer_instance)
  rw [map_zero]
  have h := ConcreteCategory.congr_hom
    (leftTorResolutionOneIso_coefficient R M Polynomial.X X_rightRegular L twoM) leftTorChosenTwo
  simpa only [leftTorChosenTwo, AddCommGrpCat.comp_apply, leftTorResolutionClass_read,
    annihilatorMap, twoM_two] using h

abbrev IntrinsicLeftTor :=
  (((ModuleCat.BalancedTensor.groupBifunctor R).obj M).leftDerived 1).obj
    (leftQuotient.{0, 0} R Polynomial.X)

def intrinsicLeftOne : IntrinsicLeftTor := principalLeftTorOneClass R M Polynomial.X
  X_rightRegular (1 : k) (right_X_smul_zero 1)

def intrinsicLeftTwo : IntrinsicLeftTor := principalLeftTorOneClass R M Polynomial.X
  X_rightRegular (2 : k) (right_X_smul_zero 2)

abbrev presentationTwo : IntrinsicLeftTor ⟶ IntrinsicLeftTor :=
  principalLeftTorPresentationMap R M Polynomial.X Polynomial.X
    (Polynomial.C (2 : k)) (Polynomial.C (2 : k)) (mul_comm _ _)

theorem actual_presentation_two_one : presentationTwo intrinsicLeftOne = intrinsicLeftTwo := by
  have h2 : op (Polynomial.C (2 : k) : R) • (1 : k) = 2 := by
    change (1 : k) * evaluation (Polynomial.C (2 : k)) = 2
    simp [evaluation]
  simpa only [presentationTwo, intrinsicLeftOne, intrinsicLeftTwo, h2] using
    principalLeftTorPresentationMap_class R M Polynomial.X Polynomial.X
      (Polynomial.C (2 : k)) (Polynomial.C (2 : k)) (mul_comm _ _)
      X_rightRegular X_rightRegular (1 : k) (right_X_smul_zero 1)

theorem actual_presentation_two_nonzero : presentationTwo intrinsicLeftOne ≠ 0 := by
  rw [actual_presentation_two_one]
  exact principalLeftTorOneClass_ne_zero R M Polynomial.X X_rightRegular (2 : k)
    (right_X_smul_zero 2) (by decide)

theorem actual_presentation_two_twice_zero : presentationTwo intrinsicLeftTwo = 0 := by
  have h2 : op (Polynomial.C (2 : k) : R) • (2 : k) = 0 := by
    change (2 : k) * evaluation (Polynomial.C (2 : k)) = 0
    norm_num [evaluation]
  simpa only [presentationTwo, intrinsicLeftTwo, h2, principalLeftTorOneClass_zero] using
    principalLeftTorPresentationMap_class R M Polynomial.X Polynomial.X
      (Polynomial.C (2 : k)) (Polynomial.C (2 : k)) (mul_comm _ _)
      X_rightRegular X_rightRegular (2 : k) (right_X_smul_zero 2)

abbrev LiftM : ModuleCat.{1} Rᵐᵒᵖ := (ModuleCat.uliftFunctor.{1, 0} Rᵐᵒᵖ).obj M

def liftedLeftTor :
    (((ModuleCat.BalancedTensor.groupBifunctor R).obj LiftM).leftDerived 1).obj
      (leftQuotient.{0, 1} R Polynomial.X) :=
  principalLeftTorOneClass R LiftM Polynomial.X X_rightRegular (ULift.up (1 : k))
    (by apply ULift.ext; exact right_X_smul_zero 1)

theorem liftedLeftTor_read :
    (principalLeftTorOneIsoAt.{0, 0, 1} R Polynomial.X X_rightRegular M).hom liftedLeftTor =
      ⟨ULift.up (1 : k), by apply ULift.ext; exact right_X_smul_zero 1⟩ :=
  principalLeftTorOneClass_read R LiftM Polynomial.X X_rightRegular (ULift.up (1 : k))
    (by apply ULift.ext; exact right_X_smul_zero 1)

theorem liftedLeftTor_ne_zero : liftedLeftTor ≠ 0 :=
  principalLeftTorOneClass_ne_zero R LiftM Polynomial.X X_rightRegular (ULift.up (1 : k))
    (by apply ULift.ext; exact right_X_smul_zero 1)
    (by intro h; exact one_ne_zero (congrArg ULift.down h))

def rightPositive := CohomologyClass.mk
  (rightPrincipalExtPositiveCocycle R M Polynomial.X X_leftRegular Q rightChosenToCanonical (1 : k))

def leftPositive := CohomologyClass.mk
  (leftPrincipalExtPositiveCocycle R N Polynomial.X X_rightRegular L leftChosenToCanonical (1 : k))

theorem rightPositive_read : (rightExtResolutionOneIso R M Polynomial.X X_leftRegular Q).hom
    rightPositive = cokernel.π (AddCommGrpCat.ofHom (coefficientRightAction R Polynomial.X M))
      (1 : k) :=
  rightPrincipalExtPositiveCocycle_read R M Polynomial.X X_leftRegular Q rightChosenToCanonical 1

theorem leftPositive_read : (leftExtResolutionOneIso R N Polynomial.X X_rightRegular L).hom
    leftPositive = cokernel.π (AddCommGrpCat.ofHom (coefficientAction R Polynomial.X N)) (1 : k) :=
  leftPrincipalExtPositiveCocycle_read R N Polynomial.X X_rightRegular L leftChosenToCanonical 1

theorem rightPositive_ne_zero : rightPositive ≠ 0 := by
  simpa only [rightPositive, rightPrincipalExtPositiveCocycle_mk] using extChosen_ne_zero

theorem leftPositive_ne_zero : leftPositive ≠ 0 := by
  simpa only [leftPositive, leftPrincipalExtPositiveCocycle_mk] using leftExtChosen_ne_zero

theorem actual_signed_right_coefficient : rightExtResolutionCoefficientMap R M Polynomial.X Q twoM
    rightPositive = CohomologyClass.mk
      (rightPrincipalExtPositiveCocycle R M Polynomial.X X_leftRegular Q rightChosenToCanonical
        (2 : k)) := by
  simpa only [rightPositive, twoM_one] using
    rightPrincipalExtPositiveCocycle_coefficient R M Polynomial.X X_leftRegular Q
      rightChosenToCanonical (1 : k) twoM

theorem actual_signed_left_coefficient : leftExtResolutionCoefficientMap R N Polynomial.X L twoN
    leftPositive = CohomologyClass.mk
      (leftPrincipalExtPositiveCocycle R N Polynomial.X X_rightRegular L leftChosenToCanonical
        (2 : k)) := by
  simpa only [leftPositive, twoN_one] using
    leftPrincipalExtPositiveCocycle_coefficient R N Polynomial.X X_rightRegular L
      leftChosenToCanonical (1 : k) twoN

def rawCanonical : Ext (quotient.{0, 0} R Polynomial.X) M 1 :=
  P.extMk (regularHomFrom R M (1 : k)) 2 rfl
    (by change (ProjectiveResolution.presentationComplex (sequence R Polynomial.X)).d 2 1 ≫
          regularHomFrom R M (1 : k) = 0
        rw [ProjectiveResolution.presentationComplex_d_succ, Category.zero_comp])

theorem rawCanonical_sign : rawCanonical = -quotientExtOneClass R M Polynomial.X X_leftRegular
    (1 : k) := canonicalRightExtMk_eq_neg R M Polynomial.X X_leftRegular 1

theorem rawCanonical_ne_zero : rawCanonical ≠ 0 := by
  rw [rawCanonical_sign, neg_ne_zero]
  exact quotientExtOneClass_ne_zero_of_action_zero R M Polynomial.X X_leftRegular 1
    right_action_X_zero one_ne_zero

/-- The nonzero class of two distinguishes the native sign in characteristic four. -/
theorem rawCanonical_ne_positive :
    rawCanonical ≠ quotientExtOneClass R M Polynomial.X X_leftRegular (1 : k) := by
  intro he
  have hn : -quotientExtOneClass R M Polynomial.X X_leftRegular (1 : k) =
      quotientExtOneClass R M Polynomial.X X_leftRegular (1 : k) :=
    rawCanonical_sign.symm.trans he
  have h2 : quotientExtOneClass R M Polynomial.X X_leftRegular (2 : k) = 0 := by
    rw [← quotientExtOneIso_inv_mk R M Polynomial.X X_leftRegular (2 : k)]
    have hm : (2 : k) = (1 : k) + (1 : k) := by decide
    rw [hm]
    simp only [map_add, quotientExtOneIso_inv_mk]
    calc
      _ = -quotientExtOneClass R M Polynomial.X X_leftRegular (1 : k) +
          quotientExtOneClass R M Polynomial.X X_leftRegular (1 : k) :=
        congrArg (fun x => x + quotientExtOneClass R M Polynomial.X X_leftRegular (1 : k)) hn.symm
      _ = 0 := neg_add_cancel _
  apply extChosen_two_ne_zero
  change Q.extEquivCohomologyClass (quotientExtOneClass R M Polynomial.X X_leftRegular (2 : k)) = 0
  rw [h2, ProjectiveResolution.extEquivCohomologyClass_zero]

end MathlibExtTest.PrincipalLeftTorExtCocycleZModFour
