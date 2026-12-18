/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.PrincipalLeftTorUniverses
public import MathlibExt.Algebra.Category.ModuleCat.RegularPrincipalExtCocycles
public import MathlibExtTest.Algebra.Category.ModuleCat.RegularPrincipalExtMatrixTests
import Mathlib.Tactic

/-!
# Noncommutative native matrix controls for first principal left Tor

The original two-by-two polynomial matrices and native right evaluation
module are retained. For `a=X I,b=X² I,r=E₁₂,s=X E₁₂,m=E₂₁`, the actual
left-Tor presentation map reads `m*r=E₂₂`, which is nonzero, while `m*s=0`.
Its actual connecting reader has the same value.

The second square gives a nonzero successive image, with ordered parameter
`r*t`; the reversed parameter kills the input. The native canonical matrix
Ext constructor also has the earned negative sign relative to the original
positive Yoneda class. All matrix, polynomial and module data are native.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits MulOpposite
open ModuleCat.RegularElement CategoryTheory.LeftDerivedDelta
open MathlibExtTest.RegularPrincipalExtMatrix

namespace MathlibExtTest.PrincipalLeftTorMatrix

universe uK

variable (k : Type uK) [CommRing k] [Nontrivial k]

abbrev Tₐ : AddCommGrpCat.{uK} :=
  (((ModuleCat.BalancedTensor.groupBifunctor (R k)).obj (MR k)).leftDerived 1).obj
    (leftQuotient.{uK, uK} (R k) (a k))

abbrev Tᵦ : AddCommGrpCat.{uK} :=
  (((ModuleCat.BalancedTensor.groupBifunctor (R k)).obj (MR k)).leftDerived 1).obj
    (leftQuotient.{uK, uK} (R k) (b k))

abbrev T𝒸 : AddCommGrpCat.{uK} :=
  (((ModuleCat.BalancedTensor.groupBifunctor (R k)).obj (MR k)).leftDerived 1).obj
    (leftQuotient.{uK, uK} (R k) (c k))

def torClassA : Tₐ k :=
  principalLeftTorOneClass (R k) (MR k) (a k) (a_rightRegular k) (mR k)
    (congrArg (fun f : MR k →+ MR k => f (mR k))
      (right_action_zero k (a k) (evaluation_a k)))

def torClassB : Tᵦ k :=
  principalLeftTorOneClass (R k) (MR k) (b k) (b_rightRegular k) (e22R k)
    (congrArg (fun f : MR k →+ MR k => f (e22R k))
      (right_action_zero k (b k) (evaluation_b k)))

def torClassC : T𝒸 k :=
  principalLeftTorOneClass (R k) (MR k) (c k) (c_rightRegular k) (mR k)
    (congrArg (fun f : MR k →+ MR k => f (mR k))
      (right_action_zero k (c k) (evaluation_c k)))

abbrev torMap : Tₐ k ⟶ Tᵦ k :=
  principalLeftTorPresentationMap (R k) (MR k) (a k) (b k) (r k) (s k) (left_condition k)

abbrev torMap' : Tᵦ k ⟶ T𝒸 k :=
  principalLeftTorPresentationMap (R k) (MR k) (b k) (c k) (t k) (u k) (left_condition' k)

theorem actual_leftTor_matrix_class : torMap k (torClassA k) = torClassB k := by
  have hr : op (r k) • mR k = e22R k := right_r_m k
  simpa only [torMap, torClassA, torClassB, hr] using
    principalLeftTorPresentationMap_class (R k) (MR k) (a k) (b k) (r k) (s k)
      (left_condition k) (a_rightRegular k) (b_rightRegular k) (mR k)
        (congrArg (fun f : MR k →+ MR k => f (mR k))
          (right_action_zero k (a k) (evaluation_a k)))

theorem actual_leftTor_matrix_read :
    ((principalLeftTorOneIso (R k) (MR k) (b k) (b_rightRegular k)).hom
      (torMap k (torClassA k))).val = e22R k := by
  rw [actual_leftTor_matrix_class]
  exact congrArg Subtype.val
    (principalLeftTorOneClass_read (R k) (MR k) (b k) (b_rightRegular k) (e22R k)
      (congrArg (fun f : MR k →+ MR k => f (e22R k))
        (right_action_zero k (b k) (evaluation_b k))))

theorem actual_leftTor_matrix_nonzero : torMap k (torClassA k) ≠ 0 := by
  rw [actual_leftTor_matrix_class]
  exact principalLeftTorOneClass_ne_zero (R k) (MR k) (b k) (b_rightRegular k) (e22R k)
    (congrArg (fun f : MR k →+ MR k => f (e22R k))
      (right_action_zero k (b k) (evaluation_b k))) (matrixSingle_ne_zero k 1 1)

theorem actual_leftTor_input_nonzero : torClassA k ≠ 0 := by
  intro h
  apply actual_leftTor_matrix_nonzero k
  rw [h, map_zero]

/-- The first native presentation component survives while the second coefficient action is zero. -/
theorem actual_first_component_nonzero_second_zero :
    torMap k (torClassA k) ≠ 0 ∧ op (s k) • mR k = 0 :=
  ⟨actual_leftTor_matrix_nonzero k, right_s_m_zero k⟩

/-- The actual native balanced tensor unit already detects the noncommutative right action. -/
theorem native_matrix_tensor_unit :
    letI : Module ℤ (leftRegular.{uK, uK} (R k)) :=
      Module.compHom (leftRegular.{uK, uK} (R k)) (algebraMap ℤ (R k))
    (regularLeftTensorUnitHom (R k) (MR k)).hom
      (TensorProduct.Balanced.mk ℤ (R k) (MR k) (leftRegular.{uK, uK} (R k))
        (mR k) (ULift.up (op (op (r k))))) = e22R k := by
  rw [regularLeftTensorUnitHom_mk]
  exact right_r_m k

/-- The original connecting arrow reads the same nonzero matrix coefficient. -/
theorem actual_leftTor_matrix_connecting :
    (LDdelta ((ModuleCat.BalancedTensor.groupBifunctor (R k)).obj (MR k)) 0
      (leftSequence (R k) (b k)) (leftSequence_shortExact (R k) (b k) (b_rightRegular k)) ≫
        ((ModuleCat.BalancedTensor.groupBifunctor (R k)).obj (MR k)).fromLeftDerivedZero.app
          (leftRegular.{uK, uK} (R k)) ≫ (regularLeftTensorUnitIso (R k) (MR k)).hom)
      (torMap k (torClassA k)) = e22R k := by
  rw [actual_leftTor_matrix_class]
  exact principalLeftTorOneClass_connecting (R k) (MR k) (b k) (b_rightRegular k) (e22R k)
    (congrArg (fun f : MR k →+ MR k => f (e22R k))
      (right_action_zero k (b k) (evaluation_b k)))

theorem actual_leftTor_second_class : torMap' k (torClassB k) = torClassC k := by
  have ht : op (t k) • e22R k = mR k := by
    change e22R k * evaluation k (t k) = mR k
    rw [evaluation_t]
    simp [e22R, mR, Matrix.single_mul_single]
  simpa only [torMap', torClassB, torClassC, ht] using
    principalLeftTorPresentationMap_class (R k) (MR k) (b k) (c k) (t k) (u k)
      (left_condition' k) (b_rightRegular k) (c_rightRegular k) (e22R k)
        (congrArg (fun f : MR k →+ MR k => f (e22R k))
          (right_action_zero k (b k) (evaluation_b k)))

theorem actual_leftTor_ordered_composition : torMap k ≫ torMap' k =
    principalLeftTorPresentationMap (R k) (MR k) (a k) (c k) (r k * t k) (s k * u k)
      (leftPresentation_comp_condition (R k) (a k) (b k) (c k) (r k) (s k) (t k) (u k)
        (left_condition k) (left_condition' k)) :=
  principalLeftTorPresentationMap_comp (R k) (MR k) (a k) (b k) (c k) (r k) (s k) (t k) (u k)
    (left_condition k) (left_condition' k)

theorem actual_leftTor_composed_class : torMap' k (torMap k (torClassA k)) = torClassC k := by
  rw [actual_leftTor_matrix_class, actual_leftTor_second_class]

theorem actual_leftTor_composition_nonzero : torMap' k (torMap k (torClassA k)) ≠ 0 := by
  rw [actual_leftTor_composed_class]
  exact principalLeftTorOneClass_ne_zero (R k) (MR k) (c k) (c_rightRegular k) (mR k)
    (congrArg (fun f : MR k →+ MR k => f (mR k))
      (right_action_zero k (c k) (evaluation_c k))) (matrixSingle_ne_zero k 1 0)

theorem wrong_reversed_parameter_zero : op (t k * r k) • mR k = 0 := by
  change mR k * evaluation k (t k * r k) = 0
  rw [(evaluation k).map_mul, evaluation_t, evaluation_r]
  simp [mR, Matrix.single_mul_single]

/-- The actual nonzero composite and zero reversed action distinguish the noncommutative order. -/
theorem actual_noncommutative_order :
    torMap' k (torMap k (torClassA k)) ≠ 0 ∧ op (t k * r k) • mR k = 0 ∧
      r k * t k ≠ t k * r k :=
  ⟨actual_leftTor_composition_nonzero k, wrong_reversed_parameter_zero k,
    matrixUnits_noncommute k⟩

def rawMatrixExt : Ext (quotient.{uK, uK} (R k) (a k)) (MR k) 1 :=
  (projectiveResolution (R k) (a k) (a_leftRegular k)).extMk
    (regularHomFrom (R k) (MR k) (mR k)) 2 rfl
    (by change (ProjectiveResolution.presentationComplex (sequence (R k) (a k))).d 2 1 ≫
          regularHomFrom (R k) (MR k) (mR k) = 0
        rw [ProjectiveResolution.presentationComplex_d_succ, Category.zero_comp])

theorem native_matrix_extMk_sign : rawMatrixExt k =
    -quotientExtOneClass (R k) (MR k) (a k) (a_leftRegular k) (mR k) :=
  canonicalRightExtMk_eq_neg (R k) (MR k) (a k) (a_leftRegular k) (mR k)

theorem native_matrix_extMk_nonzero : rawMatrixExt k ≠ 0 := by
  rw [native_matrix_extMk_sign, neg_ne_zero]
  exact quotientExtOneClass_ne_zero_of_action_zero (R k) (MR k) (a k) (a_leftRegular k) (mR k)
    (right_action_zero k (a k) (evaluation_a k)) (matrixSingle_ne_zero k 1 0)

end MathlibExtTest.PrincipalLeftTorMatrix
