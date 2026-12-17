/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.RegularElementTor
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# A regular polynomial scalar over a ring with zero divisors

The scalar `X` is left-regular in `ZMod 6[X]`, although the constant
polynomials two and three are nonzero with zero product. Evaluation at the
nonzero square-zero element gives the actual coefficient module. Its lift
to universe one contains an explicit nonzero element killed by `X`.
The canonical principal-right-quotient computation gives a nonzero derived
tensor class, its original connecting reader and actual coefficient maps.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits ModuleCat.RegularElement

namespace MathlibExtTest.RegularElementTorZModSix

abbrev k := ZMod 6
abbrev R := Polynomial k
abbrev S := TrivSqZeroExt k k

def epsilon : S := TrivSqZeroExt.inr 1
def evaluation : R →+* S := (Polynomial.aeval epsilon).toRingHom

instance coefficientModule : Module R S := Module.compHom S evaluation

def N₀ : ModuleCat.{0} R := ModuleCat.of R S
abbrev L : ModuleCat.{0} R ⥤ ModuleCat.{1} R := ModuleCat.uliftFunctor.{1, 0} R
abbrev N : ModuleCat.{1} R := L.obj N₀
def n : N := ULift.up epsilon

theorem X_leftRegular : IsLeftRegular (Polynomial.X : R) := by
  intro p q h
  apply Polynomial.ext
  intro i
  have hi := congrArg (fun f : R => f.coeff (i + 1)) h
  simpa only [Polynomial.coeff_X_mul] using hi

theorem epsilon_ne_zero : epsilon ≠ 0 := by
  intro h
  have hs := congrArg TrivSqZeroExt.snd h
  norm_num [epsilon, TrivSqZeroExt.inr] at hs

theorem X_epsilon_zero : (Polynomial.X : R) • epsilon = 0 := by
  change evaluation Polynomial.X * epsilon = 0
  simp [evaluation, epsilon]

theorem n_ne_zero : n ≠ 0 := by
  intro h
  apply epsilon_ne_zero
  exact congrArg ULift.down h

theorem X_n_zero : (Polynomial.X : R) • n = 0 := by
  change ULift.up ((Polynomial.X : R) • epsilon) = ULift.up (0 : S)
  rw [X_epsilon_zero]

theorem constantTwo_nonzero : (Polynomial.C (2 : k) : R) ≠ 0 := by
  intro h
  have hc := congrArg (fun p : R => p.coeff 0) h
  norm_num at hc

theorem constantThree_nonzero : (Polynomial.C (3 : k) : R) ≠ 0 := by
  intro h
  have hc := congrArg (fun p : R => p.coeff 0) h
  norm_num at hc

theorem constantTwo_mul_constantThree :
    (Polynomial.C (2 : k) : R) * Polynomial.C (3 : k) = 0 := by
  rw [← Polynomial.C_mul]
  norm_num

abbrev T : AddCommGrpCat.{1} :=
  ((rightTensorGroup.{0, 1} R N).leftDerived 1).obj (quotient.{0, 1} R Polynomial.X)

def torClass : T :=
  principalRightTorOneClass.{0, 1} R N Polynomial.X X_leftRegular n X_n_zero

theorem torClass_ne_zero : torClass ≠ 0 :=
  principalRightTorOneClass_ne_zero.{0, 1} R N Polynomial.X X_leftRegular n X_n_zero n_ne_zero

theorem torClass_read :
    (principalRightTorOneIso.{0, 1} R N Polynomial.X X_leftRegular).hom.hom torClass =
      ⟨n, X_n_zero⟩ :=
  principalRightTorOneClass_read.{0, 1} R N Polynomial.X X_leftRegular n X_n_zero

theorem torClass_connecting_read :
    (LDdelta (rightTensorGroup.{0, 1} R N) 0 (sequence.{0, 1} R Polynomial.X)
        (sequence_shortExact.{0, 1} R Polynomial.X X_leftRegular) ≫
      (rightTensorGroup.{0, 1} R N).fromLeftDerivedZero.app (rightRegular.{0, 1} R) ≫
        (regularRightTensorUnitIso.{0, 1} R N).hom).hom torClass = n := by
  have h := principalRightTorOneIso_hom_inclusion.{0, 1} R N Polynomial.X X_leftRegular
  have hv := ConcreteCategory.congr_hom h torClass
  simpa only [AddCommGrpCat.comp_apply, torClass_read, annihilatorInclusion] using hv.symm

def twoN : N := (2 : ℤ) • n
def threeN : N := (3 : ℤ) • n

theorem twoN_ne_zero : twoN ≠ 0 := by
  intro h
  have hd := congrArg ULift.down h
  have hs := congrArg TrivSqZeroExt.snd hd
  norm_num [twoN, n, epsilon, TrivSqZeroExt.inr] at hs

theorem threeN_ne_zero : threeN ≠ 0 := by
  intro h
  have hd := congrArg ULift.down h
  have hs := congrArg TrivSqZeroExt.snd hd
  norm_num [threeN, n, epsilon, TrivSqZeroExt.inr] at hs

theorem X_twoN_zero : (Polynomial.X : R) • twoN = 0 := by
  dsimp only [twoN]
  rw [smul_comm, X_n_zero, smul_zero]

theorem X_threeN_zero : (Polynomial.X : R) • threeN = 0 := by
  dsimp only [threeN]
  rw [smul_comm, X_n_zero, smul_zero]

def torClassTwo : T :=
  principalRightTorOneClass.{0, 1} R N Polynomial.X X_leftRegular twoN X_twoN_zero
def torClassThree : T :=
  principalRightTorOneClass.{0, 1} R N Polynomial.X X_leftRegular threeN X_threeN_zero

theorem torClassTwo_ne_zero : torClassTwo ≠ 0 :=
  principalRightTorOneClass_ne_zero.{0, 1} R N Polynomial.X X_leftRegular
    twoN X_twoN_zero twoN_ne_zero

theorem torClassThree_ne_zero : torClassThree ≠ 0 :=
  principalRightTorOneClass_ne_zero.{0, 1} R N Polynomial.X X_leftRegular
    threeN X_threeN_zero threeN_ne_zero

def coefficientTwo : N ⟶ N := (2 : ℤ) • 𝟙 N
def coefficientThree : N ⟶ N := (3 : ℤ) • 𝟙 N

def derivedTwo : T ⟶ T :=
  (NatTrans.leftDerived ((ModuleCat.BalancedTensor.groupBifunctor R).flip.map coefficientTwo) 1).app
    (quotient.{0, 1} R Polynomial.X)
def derivedThree : T ⟶ T :=
  (NatTrans.leftDerived
    ((ModuleCat.BalancedTensor.groupBifunctor R).flip.map coefficientThree) 1).app
    (quotient.{0, 1} R Polynomial.X)

theorem derivedTwo_torClass : derivedTwo torClass = torClassTwo :=
  principalRightTorOneClass_coefficient.{0, 1} R N Polynomial.X X_leftRegular n X_n_zero
    coefficientTwo

theorem derivedThree_torClass : derivedThree torClass = torClassThree :=
  principalRightTorOneClass_coefficient.{0, 1} R N Polynomial.X X_leftRegular n X_n_zero
    coefficientThree

theorem coefficientTwo_threeN_zero : coefficientTwo.hom threeN = 0 := by
  apply ULift.ext
  ext <;> norm_num [coefficientTwo, threeN, n, epsilon, TrivSqZeroExt.inr]

theorem derivedTwo_torClassThree_zero : derivedTwo torClassThree = 0 := by
  have h := principalRightTorOneClass_coefficient.{0, 1} R N Polynomial.X X_leftRegular
    threeN X_threeN_zero coefficientTwo
  simpa only [derivedTwo, torClassThree, coefficientTwo_threeN_zero,
    principalRightTorOneClass_zero] using h

theorem derivedTwo_not_mono : ¬ Mono derivedTwo := by
  intro h
  have hi := (AddCommGrpCat.mono_iff_injective derivedTwo).1 h
  apply torClassThree_ne_zero
  apply hi
  simp only [derivedTwo_torClassThree_zero, map_zero]

example : IsLeftRegular (Polynomial.X : R) := X_leftRegular
example : (Polynomial.C (2 : k) : R) ≠ 0 := constantTwo_nonzero
example : (Polynomial.C (3 : k) : R) ≠ 0 := constantThree_nonzero
example : (Polynomial.C (2 : k) : R) * Polynomial.C (3 : k) = 0 := constantTwo_mul_constantThree
example : n ≠ 0 := n_ne_zero
example : (Polynomial.X : R) • n = 0 := X_n_zero
example : torClass ≠ 0 := torClass_ne_zero
example : derivedTwo torClass = torClassTwo := derivedTwo_torClass
example : torClassTwo ≠ 0 := torClassTwo_ne_zero
example : derivedThree torClass = torClassThree := derivedThree_torClass
example : torClassThree ≠ 0 := torClassThree_ne_zero
example : derivedTwo torClassThree = 0 := derivedTwo_torClassThree_zero
example : ¬ Mono derivedTwo := derivedTwo_not_mono

end MathlibExtTest.RegularElementTorZModSix
