/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.PrincipalTorPresentationCriteria
public import MathlibExt.Algebra.Category.ModuleCat.PrincipalTorCoefficientEndomorphisms
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Flat.TorsionFree
meta import Mathlib.Tactic

/-!
# Surjective coefficients and the actual principal Tor obstruction

Reduction `ℤ → ℤ/6` is an actual surjective linear coefficient map. For
the regular presentation scalar two, its source has no nonzero
annihilated coefficient, while the original target coefficient three is
nonzero and annihilated. The induced first Tor coefficient map is
therefore not epic.

The actual coefficient endomorphism given by multiplication by two is
nonzero on `ℤ/6`, but its entire principal Tor action is zero. The target
Tor class is constructed from coefficient three before these readers
are used. Nonflatness is established independently from that same raw
torsion, and is not used as a premise giving a nonzero Tor class.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits ModuleCat.RegularElement

namespace MathlibExtTest.PrincipalTorCoefficientZModSix

abbrev Z : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
abbrev N : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ZMod 6)

theorem two_leftRegular : IsLeftRegular (2 : ℤ) := by
  intro x y h
  exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) h

def reduction : Z ⟶ N := ModuleCat.ofHom
  { toFun := fun x => (x : ZMod 6)
    map_add' := fun x y => Int.cast_add x y
    map_smul' := fun r x => by
      change ((r * x : ℤ) : ZMod 6) = r • (x : ZMod 6)
      simp only [Int.cast_mul, zsmul_eq_mul] }

theorem reduction_epi : Epi reduction := by
  apply (ModuleCat.epi_iff_surjective reduction).2
  intro x
  refine ⟨(x.val : ℤ), ?_⟩
  change (((x.val : ℕ) : ℤ) : ZMod 6) = x
  simp

theorem target_three_ne_zero : (3 : N) ≠ 0 := by decide

theorem target_three_annihilated : (2 : ℤ) • (3 : N) = 0 := by
  norm_num [zsmul_eq_mul]

theorem source_annihilator_zero (m : Z) (hm : (2 : ℤ) • m = 0) : m = 0 := by
  change (2 : ℤ) * m = 0 at hm
  exact (mul_eq_zero.mp hm).resolve_left (by decide : (2 : ℤ) ≠ 0)

/-- The original nonzero target coefficient gives its actual first-derived class. -/
def targetClass :
    ((rightTensorGroup.{0, 0} ℤ N).leftDerived 1).obj (quotient.{0, 0} ℤ 2) :=
  principalRightTorOneClass ℤ N 2 two_leftRegular 3 target_three_annihilated

theorem targetClass_ne_zero : targetClass ≠ 0 :=
  principalRightTorOneClass_ne_zero ℤ N 2 two_leftRegular 3 target_three_annihilated
    target_three_ne_zero

/-- Ordinary surjectivity does not supply the needed annihilated source lift. -/
theorem firstDerived_reduction_not_epi :
    ¬ Epi ((NatTrans.leftDerived ((ModuleCat.BalancedTensor.groupBifunctor ℤ).flip.map reduction)
      1).app (quotient.{0, 0} ℤ 2)) := by
  intro h
  obtain ⟨m, hm, hg⟩ := (principalRightTorCoefficient_epi_iff ℤ Z reduction 2 two_leftRegular).1 h
    3 target_three_annihilated
  have hz := source_annihilator_zero m hm
  rw [hz, map_zero] at hg
  exact target_three_ne_zero hg.symm

def twice : End N :=
  End.of (ModuleCat.ofHom ((2 : ℤ) • (LinearMap.id : N →ₗ[ℤ] N)))

theorem twice_ne_zero : twice ≠ 0 := by
  intro h
  have he := congrArg (fun f : End N => f.asHom.hom (1 : ZMod 6)) h
  change (2 : ℤ) • (1 : ZMod 6) = 0 at he
  norm_num [zsmul_eq_mul] at he

/-- The nonzero original coefficient endomorphism is zero on the whole actual annihilator. -/
theorem twice_annihilator_action_zero :
    principalAnnihilatorCoefficientEndRingHom ℤ N 2 twice = 0 := by
  apply (principalAnnihilatorCoefficientEndRingHom_eq_zero_iff ℤ N 2 twice).2
  intro n hn
  change (2 : ℤ) • n = 0
  exact hn

theorem twice_firstDerived_coefficient_zero :
    (NatTrans.leftDerived ((ModuleCat.BalancedTensor.groupBifunctor ℤ).flip.map twice.asHom) 1).app
      (quotient.{0, 0} ℤ 2) = 0 :=
  (principalAnnihilatorCoefficientEndRingHom_derived_zero_iff ℤ N 2 two_leftRegular twice).1
    twice_annihilator_action_zero

/-- Nonflatness is a separate consequence of the actual original three-torsion coefficient. -/
theorem coefficient_not_flat : ¬ Module.Flat ℤ N := by
  intro h
  letI coefficientFlat := h
  have hr : IsRegular (2 : ℤ) :=
    ⟨two_leftRegular, fun x y hxy => mul_right_cancel₀ (by decide : (2 : ℤ) ≠ 0) hxy⟩
  have hi := Module.Flat.isSMulRegular_of_isRegular (M := N) hr
  exact target_three_ne_zero (hi (by
    rw [target_three_annihilated, smul_zero]))

example : Epi reduction ∧
    ¬ Epi ((NatTrans.leftDerived ((ModuleCat.BalancedTensor.groupBifunctor ℤ).flip.map reduction)
      1).app (quotient.{0, 0} ℤ 2)) :=
  ⟨reduction_epi, firstDerived_reduction_not_epi⟩

example : targetClass ≠ 0 ∧
    (NatTrans.leftDerived ((ModuleCat.BalancedTensor.groupBifunctor ℤ).flip.map twice.asHom) 1).app
      (quotient.{0, 0} ℤ 2) targetClass = 0 := by
  constructor
  · exact targetClass_ne_zero
  · rw [twice_firstDerived_coefficient_zero]
    rfl

example : twice ≠ 0 ∧ principalAnnihilatorCoefficientEndRingHom ℤ N 2 twice = 0 :=
  ⟨twice_ne_zero, twice_annihilator_action_zero⟩

example : ¬ Module.Flat ℤ N ∧ targetClass ≠ 0 := ⟨coefficient_not_flat, targetClass_ne_zero⟩

end MathlibExtTest.PrincipalTorCoefficientZModSix
