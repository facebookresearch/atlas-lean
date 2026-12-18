/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.RegularElementExtRingCoherence
public import MathlibExt.Algebra.Category.ModuleCat.RegularElementLeftExtCoherence
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Algebra.Module.Opposite
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Noncommutative principal Ext maps on native matrix modules

Two-by-two polynomial matrices act on coefficient matrices by entrywise
evaluation at zero. Native regular left and right modules give two
different Ext readers. For `a=X I,b=X² I,r=E₁₂,s=X E₁₂` and `m=E₂₁`,
the actual right-module Ext pullback reads `m*r=E₂₂`, while the actual
left-module pullback reads `r*m=E₁₁`. Both are nonzero; the respective
degree-zero `s` actions are zero.

The second square detects the reversed categorical order: right coefficients
use `t*r` and left coefficients use `r*t`. The native polynomial ring map
from integer matrices to matrices over `ZMod 6` also preserves the original
positive coefficient class under actual exact restriction and pullback.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits ModuleCat.RegularElement
open MulOpposite

namespace MathlibExtTest.RegularPrincipalExtMatrix

universe uK

variable (k : Type uK) [CommRing k] [Nontrivial k]

abbrev R := Matrix (Fin 2) (Fin 2) (Polynomial k)
abbrev S := Matrix (Fin 2) (Fin 2) k

def evaluation : R k →+* S k := (Polynomial.evalRingHom (0 : k)).mapMatrix
instance rightCoefficientModule : Module (R k)ᵐᵒᵖ (S k) :=
  Module.compHom (S k) (evaluation k).op
instance leftCoefficientModule : Module (R k) (S k) := Module.compHom (S k) (evaluation k)

def MR : ModuleCat.{uK} (R k)ᵐᵒᵖ := ModuleCat.of (R k)ᵐᵒᵖ (S k)
def ML : ModuleCat.{uK} (R k) := ModuleCat.of (R k) (S k)
def a : R k := (Polynomial.X : Polynomial k) • (1 : R k)
def b : R k := (Polynomial.X ^ 2 : Polynomial k) • (1 : R k)
def c : R k := (Polynomial.X ^ 3 : Polynomial k) • (1 : R k)
def r : R k := Matrix.single 0 1 1
def s : R k := (Polynomial.X : Polynomial k) • r k
def t : R k := Matrix.single 1 0 1
def u : R k := (Polynomial.X : Polynomial k) • t k
def mR : MR k := Matrix.single 1 0 1
def mL : ML k := Matrix.single 1 0 1
def e22R : MR k := Matrix.single 1 1 1
def e11L : ML k := Matrix.single 0 0 1
def nR : MR k := Matrix.single 0 1 1
def nL : ML k := Matrix.single 0 1 1

theorem X_leftRegular : IsLeftRegular (Polynomial.X : Polynomial k) := by
  intro p q h
  apply Polynomial.ext
  intro n
  have hn := congrArg (fun f : Polynomial k => f.coeff (n + 1)) h
  simpa only [Polynomial.coeff_X_mul] using hn

theorem scalar_leftRegular (p : Polynomial k) (hp : IsLeftRegular p) :
    IsLeftRegular (p • (1 : R k)) := by
  intro M N h
  apply Matrix.ext
  intro i j
  apply hp
  have hh := congrArg (fun Q : R k => Q i j) h
  simpa only [Matrix.smul_mul, one_mul, Matrix.smul_apply, smul_eq_mul] using hh

theorem scalar_rightRegular (p : Polynomial k) (hp : IsLeftRegular p) :
    IsRightRegular (p • (1 : R k)) := by
  intro M N h
  apply Matrix.ext
  intro i j
  apply hp
  have hh := congrArg (fun Q : R k => Q i j) h
  simpa only [Matrix.mul_smul, mul_one, Matrix.smul_apply, smul_eq_mul] using hh

theorem a_leftRegular : IsLeftRegular (a k) := scalar_leftRegular k _ (X_leftRegular k)
theorem b_leftRegular : IsLeftRegular (b k) :=
  scalar_leftRegular k _ (IsLeftRegular.pow 2 (X_leftRegular k))
theorem c_leftRegular : IsLeftRegular (c k) :=
  scalar_leftRegular k _ (IsLeftRegular.pow 3 (X_leftRegular k))
theorem a_rightRegular : IsRightRegular (a k) := scalar_rightRegular k _ (X_leftRegular k)
theorem b_rightRegular : IsRightRegular (b k) :=
  scalar_rightRegular k _ (IsLeftRegular.pow 2 (X_leftRegular k))
theorem c_rightRegular : IsRightRegular (c k) :=
  scalar_rightRegular k _ (IsLeftRegular.pow 3 (X_leftRegular k))

theorem right_condition : b k * r k = s k * a k := by
  simp only [a, b, s, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
    smul_smul, pow_two]

theorem left_condition : r k * b k = a k * s k := by
  simp only [a, b, s, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
    smul_smul, pow_two]

theorem right_condition' : c k * t k = u k * b k := by
  simp only [b, c, u, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, smul_smul]
  rw [← pow_succ']

theorem left_condition' : t k * c k = b k * u k := by
  simp only [b, c, u, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, smul_smul]
  rw [← pow_succ]

theorem evaluation_a : evaluation k (a k) = 0 := by
  ext i j
  change Polynomial.eval 0 ((a k) i j) = 0
  simp [a, Matrix.smul_apply, smul_eq_mul]

theorem evaluation_b : evaluation k (b k) = 0 := by
  ext i j
  change Polynomial.eval 0 ((b k) i j) = 0
  simp [b, Matrix.smul_apply, smul_eq_mul]

theorem evaluation_c : evaluation k (c k) = 0 := by
  ext i j
  change Polynomial.eval 0 ((c k) i j) = 0
  simp [c, Matrix.smul_apply, smul_eq_mul]

theorem evaluation_s : evaluation k (s k) = 0 := by
  ext i j
  change Polynomial.eval 0 ((s k) i j) = 0
  simp [s, Matrix.smul_apply, smul_eq_mul]

theorem evaluation_r : evaluation k (r k) = Matrix.single 0 1 1 := by
  change (Matrix.single 0 1 (1 : Polynomial k)).map (Polynomial.evalRingHom 0) = _
  simp only [Matrix.map_single, map_one]

theorem evaluation_t : evaluation k (t k) = Matrix.single 1 0 1 := by
  change (Matrix.single 1 0 (1 : Polynomial k)).map (Polynomial.evalRingHom 0) = _
  simp only [Matrix.map_single, map_one]

theorem right_action_zero (p : R k) (hp : evaluation k p = 0) :
    coefficientRightAction (R k) p (MR k) = 0 := by
  apply AddMonoidHom.ext
  intro m
  change (m : S k) * evaluation k p = 0
  rw [hp, mul_zero]

theorem left_action_zero (p : R k) (hp : evaluation k p = 0) :
    coefficientAction (R k) p (ML k) = 0 := by
  apply AddMonoidHom.ext
  intro m
  change evaluation k p * (m : S k) = 0
  rw [hp, zero_mul]

theorem matrixSingle_ne_zero (i j : Fin 2) : (Matrix.single i j (1 : k) : S k) ≠ 0 := by
  intro h
  have hh := congrArg (fun M : S k => M i j) h
  exact (one_ne_zero : (1 : k) ≠ 0)
    (by simpa only [Matrix.single_apply_same, Matrix.zero_apply] using hh)

theorem right_r_m : coefficientRightAction (R k) (r k) (MR k) (mR k) = e22R k := by
  change Matrix.single 1 0 (1 : k) * evaluation k (r k) = Matrix.single 1 1 1
  rw [evaluation_r, Matrix.single_mul_single_same, one_mul]

theorem left_r_m : r k • mL k = e11L k := by
  change evaluation k (r k) * Matrix.single 1 0 (1 : k) = Matrix.single 0 0 1
  rw [evaluation_r, Matrix.single_mul_single_same, one_mul]

theorem right_s_m_zero : coefficientRightAction (R k) (s k) (MR k) (mR k) = 0 := by
  rw [right_action_zero k (s k) (evaluation_s k)]

theorem left_s_m_zero : s k • mL k = 0 := by
  change evaluation k (s k) * (mL k : S k) = 0
  rw [evaluation_s, zero_mul]

abbrev rightMap := quotientExtOnePullback (R k) (MR k) (a k) (b k) (r k) (s k)
  (right_condition k)
abbrev leftMap := leftQuotientExtOnePullback (R k) (ML k) (a k) (b k) (r k) (s k)
  (left_condition k)

/-- The actual right Ext pullback has its positive reader `E₂₁ E₁₂=E₂₂`. -/
theorem rightMap_class :
    rightMap k (quotientExtOneClass (R k) (MR k) (b k) (b_leftRegular k) (mR k)) =
      quotientExtOneClass (R k) (MR k) (a k) (a_leftRegular k) (e22R k) := by
  simpa only [rightMap, right_r_m] using quotientExtOnePullback_class
    (R k) (MR k) (a k) (b k) (r k) (s k) (right_condition k)
      (a_leftRegular k) (b_leftRegular k) (mR k)

/-- The actual left Ext pullback has its different positive reader `E₁₂ E₂₁=E₁₁`. -/
theorem leftMap_class :
    leftMap k (leftQuotientExtOneClass (R k) (ML k) (b k) (b_rightRegular k) (mL k)) =
      leftQuotientExtOneClass (R k) (ML k) (a k) (a_rightRegular k) (e11L k) := by
  simpa only [leftMap, left_r_m] using leftQuotientExtOnePullback_class
    (R k) (ML k) (a k) (b k) (r k) (s k) (left_condition k)
      (a_rightRegular k) (b_rightRegular k) (mL k)

theorem rightMap_class_ne_zero :
    rightMap k (quotientExtOneClass (R k) (MR k) (b k) (b_leftRegular k) (mR k)) ≠ 0 := by
  rw [rightMap_class]
  exact quotientExtOneClass_ne_zero_of_action_zero (R k) (MR k) (a k) (a_leftRegular k)
    (right_action_zero k (a k) (evaluation_a k)) (e22R k) (matrixSingle_ne_zero k 1 1)

theorem leftMap_class_ne_zero :
    leftMap k (leftQuotientExtOneClass (R k) (ML k) (b k) (b_rightRegular k) (mL k)) ≠ 0 := by
  rw [leftMap_class]
  exact leftQuotientExtOneClass_ne_zero_of_action_zero (R k) (ML k) (a k) (a_rightRegular k)
    (left_action_zero k (a k) (evaluation_a k)) (e11L k) (matrixSingle_ne_zero k 0 0)

/-- The source Yoneda connecting representative itself is retained on the right. -/
theorem rightMap_connecting_class :
    rightMap k (quotientExtOneClass (R k) (MR k) (b k) (b_leftRegular k) (mR k)) =
      (sequence_shortExact (R k) (a k) (a_leftRegular k)).extClass.comp
        (Ext.mk₀ (regularHomFrom (R k) (MR k) (e22R k))) (add_zero 1) := by
  rw [rightMap_class]
  rfl

/-- The source Yoneda connecting representative is also retained in the actual left category. -/
theorem leftMap_connecting_class :
    leftMap k (leftQuotientExtOneClass (R k) (ML k) (b k) (b_rightRegular k) (mL k)) =
      (leftSequence_shortExact (R k) (a k) (a_rightRegular k)).extClass.comp
        (Ext.mk₀ (leftRegularHomFrom (R k) (ML k) (e11L k))) (add_zero 1) := by
  rw [leftMap_class]
  rfl

theorem right_composite_scalar : coefficientRightAction (R k) (t k * r k) (MR k) (nR k) = nR k := by
  change Matrix.single 0 1 (1 : k) * evaluation k (t k * r k) = Matrix.single 0 1 1
  rw [map_mul, evaluation_t, evaluation_r, Matrix.single_mul_single_same, one_mul,
    Matrix.single_mul_single_same, one_mul]

theorem left_composite_scalar : (r k * t k) • nL k = nL k := by
  change evaluation k (r k * t k) * Matrix.single 0 1 (1 : k) = Matrix.single 0 1 1
  rw [map_mul, evaluation_r, evaluation_t, Matrix.single_mul_single_same, one_mul,
    Matrix.single_mul_single_same, one_mul]

theorem right_reversed_scalar_zero :
    coefficientRightAction (R k) (r k * t k) (MR k) (nR k) = 0 := by
  change Matrix.single 0 1 (1 : k) * evaluation k (r k * t k) = 0
  rw [map_mul, evaluation_r, evaluation_t, Matrix.single_mul_single_same, one_mul]
  exact Matrix.single_mul_single_of_ne (1 : k) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2)
    (by decide) (1 : k)

theorem left_reversed_scalar_zero : (t k * r k) • nL k = 0 := by
  change evaluation k (t k * r k) * Matrix.single 0 1 (1 : k) = 0
  rw [map_mul, evaluation_t, evaluation_r, Matrix.single_mul_single_same, one_mul]
  exact Matrix.single_mul_single_of_ne (1 : k) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2)
    (by decide) (1 : k)

theorem right_composite_class :
    quotientExtOnePullback (R k) (MR k) (a k) (c k) (t k * r k) (u k * s k)
        (rightPresentation_comp_condition (R k) (a k) (b k) (c k) (r k) (s k) (t k) (u k)
          (right_condition k) (right_condition' k))
      (quotientExtOneClass (R k) (MR k) (c k) (c_leftRegular k) (nR k)) =
        quotientExtOneClass (R k) (MR k) (a k) (a_leftRegular k) (nR k) := by
  simpa only [right_composite_scalar] using
    quotientExtOnePullback_class (R k) (MR k) (a k) (c k) (t k * r k) (u k * s k)
      (rightPresentation_comp_condition (R k) (a k) (b k) (c k) (r k) (s k) (t k) (u k)
        (right_condition k) (right_condition' k))
      (a_leftRegular k) (c_leftRegular k) (nR k)

theorem left_composite_class :
    leftQuotientExtOnePullback (R k) (ML k) (a k) (c k) (r k * t k) (s k * u k)
        (leftPresentation_comp_condition (R k) (a k) (b k) (c k) (r k) (s k) (t k) (u k)
          (left_condition k) (left_condition' k))
      (leftQuotientExtOneClass (R k) (ML k) (c k) (c_rightRegular k) (nL k)) =
        leftQuotientExtOneClass (R k) (ML k) (a k) (a_rightRegular k) (nL k) := by
  simpa only [left_composite_scalar] using
    leftQuotientExtOnePullback_class (R k) (ML k) (a k) (c k) (r k * t k) (s k * u k)
      (leftPresentation_comp_condition (R k) (a k) (b k) (c k) (r k) (s k) (t k) (u k)
        (left_condition k) (left_condition' k))
      (a_rightRegular k) (c_rightRegular k) (nL k)

/-- The actual polynomial matrix ring has explicitly noncommuting native matrix units. -/
theorem matrixUnits_noncommute : r k * t k ≠ t k * r k := by
  intro h
  have hh := congrArg (fun Q : R k => Q 0 0) h
  simp only [r, t, Matrix.single_mul_single_same, one_mul, Matrix.single_apply_same,
    Matrix.single, Matrix.of_apply] at hh
  norm_num at hh

end MathlibExtTest.RegularPrincipalExtMatrix

namespace MathlibExtTest.RegularPrincipalExtMatrix

def integralModSix : R ℤ →+* R (ZMod 6) :=
  (Polynomial.mapRingHom (Int.castRingHom (ZMod 6))).mapMatrix

theorem integralModSix_a : integralModSix (a ℤ) = a (ZMod 6) := by
  ext i j
  change Polynomial.map (Int.castRingHom (ZMod 6)) ((a ℤ) i j) = (a (ZMod 6)) i j
  simp [a, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]

theorem integralModSix_a_leftRegular : IsLeftRegular (integralModSix (a ℤ)) := by
  rw [integralModSix_a]
  exact a_leftRegular (ZMod 6)

theorem integralModSix_a_rightRegular : IsRightRegular (integralModSix (a ℤ)) := by
  rw [integralModSix_a]
  exact a_rightRegular (ZMod 6)

/-- The actual right exact-restriction Ext map retains the original coefficient matrix. -/
theorem actual_right_ring_class :
    quotientExtOneChangeOfRings integralModSix (MR (ZMod 6)) (a ℤ)
      (quotientExtOneClass (R (ZMod 6)) (MR (ZMod 6)) (integralModSix (a ℤ))
        integralModSix_a_leftRegular (mR (ZMod 6))) =
    quotientExtOneClass (R ℤ) (restrictedRightCoefficient integralModSix (MR (ZMod 6)))
      (a ℤ) (a_leftRegular ℤ) (mR (ZMod 6)) :=
  quotientExtOneChangeOfRings_class integralModSix (MR (ZMod 6)) (a ℤ)
    (a_leftRegular ℤ) integralModSix_a_leftRegular (mR (ZMod 6))

/-- The actual left exact-restriction Ext map has the same unchanged positive coefficient. -/
theorem actual_left_ring_class :
    leftQuotientExtOneChangeOfRings integralModSix (ML (ZMod 6)) (a ℤ)
      (leftQuotientExtOneClass (R (ZMod 6)) (ML (ZMod 6)) (integralModSix (a ℤ))
        integralModSix_a_rightRegular (mL (ZMod 6))) =
    leftQuotientExtOneClass (R ℤ) ((ModuleCat.restrictScalars integralModSix).obj (ML (ZMod 6)))
      (a ℤ) (a_rightRegular ℤ) (mL (ZMod 6)) :=
  leftQuotientExtOneChangeOfRings_class integralModSix (ML (ZMod 6)) (a ℤ)
    (a_rightRegular ℤ) integralModSix_a_rightRegular (mL (ZMod 6))

end MathlibExtTest.RegularPrincipalExtMatrix
