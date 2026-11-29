/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.Algebra.Lie.UniversalEnveloping.QuotientRestrictionCoherence
public import MathlibExt.Algebra.Lie.ModuleULift
public import Mathlib.Data.ZMod.Basic

/-!
# Nonidentity Lie restriction on genuine quotient classes

The integer Lie action on ZMod 6 is restricted along x -> 2x. The kernel of coefficient
doubling contains 3 and excludes 1. Native quotient comparison retains the nonzero class of
1, while the restricted generator has class 2. Restricting twice has generator class 4.
Coefficient lifting into a higher universe and the native scalar-restriction constraints
retain these classes.
-/

@[expose] public section
noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace MathlibExtTest.LieQuotientRestrictionCoherence

private abbrev M := ZMod 6
private abbrev N := ULift.{1} M
private instance : LieRingModule ℤ M := LieRingModule.ofAssociativeModule
private instance : LieModule ℤ ℤ M := LieModule.ofAssociativeModule

private def twice : ℤ →ₗ⁅ℤ⁆ ℤ where
  toLinearMap := (2 : ℤ) • LinearMap.id
  map_lie' := by
    intro x y
    simp only [LieRing.of_associative_ring_bracket, mul_comm, sub_self, map_zero]
    change (2 : ℤ) • (0 : ℤ) = 0
    exact smul_zero (2 : ℤ)

private def double : M →ₗ⁅ℤ,ℤ⁆ M where
  toLinearMap := (2 : ℤ) • LinearMap.id
  map_lie' := by
    intro x m
    exact (lie_smul (2 : ℤ) x m).symm

private abbrev S := double.ker
private abbrev Q := M ⧸ S.toSubmodule
private def P := LieSubmodule.restrictLieHom twice S
private abbrev QS := M ⧸ P.toSubmodule
private def compare : QS ≃ₗ[ℤ] Q := LieSubmodule.restrictQuotientLinearEquiv twice S
private def compareFour := LieSubmodule.restrictQuotientLinearEquiv (twice.comp twice) S

private def compareInside : QS ≃ₗ[ℤ] QS := by
  letI := LieRingModule.compLieHom M twice
  letI := LieModule.compLieHom M twice
  exact LieSubmodule.restrictQuotientLinearEquiv twice P

private def sourceOne : QS →ₗ[ℤ] QS := by
  letI := LieRingModule.compLieHom M twice
  letI := LieModule.compLieHom M twice
  exact LieSubmodule.Quotient.actionAsEndoMap P (1 : ℤ)

private def originalTwo : Q →ₗ[ℤ] Q := LieSubmodule.Quotient.actionAsEndoMap S (2 : ℤ)

private theorem sourceOne_mk (m : M) :
    sourceOne (Submodule.Quotient.mk m) = (Submodule.Quotient.mk ((2 : ℤ) • m) : QS) := rfl

private theorem one_not_mem : (1 : M) ∉ S := by
  change ¬ ((2 : ℤ) • (1 : M) = 0)
  decide

private theorem two_not_mem : (2 : M) ∉ S := by
  change ¬ ((2 : ℤ) • (2 : M) = 0)
  decide

private theorem three_mem : (3 : M) ∈ S := by
  change (2 : ℤ) • (3 : M) = 0
  decide

private theorem oneClass_ne_zero : (Submodule.Quotient.mk (1 : M) : Q) ≠ 0 := by
  intro h
  exact one_not_mem ((Submodule.Quotient.mk_eq_zero S.toSubmodule).mp h)

private def up : M →ₗ⁅ℤ,ℤ⁆ N := ULift.upLieModuleHom ℤ M ℤ
private abbrev T := S.map up
private def PN := LieSubmodule.restrictLieHom twice T
private abbrev QN := N ⧸ T.toSubmodule
private abbrev QNS := N ⧸ PN.toSubmodule
private def compareN : QNS ≃ₗ[ℤ] QN := LieSubmodule.restrictQuotientLinearEquiv twice T
private def upRestricted := LieModuleHom.restrictLieHom twice up
private theorem up_preserves : S ≤ T.comap up := by
  intro m hm
  exact ⟨m, hm, rfl⟩

private def quotientUp : Q →ₗ[ℤ] QN := (LieSubmodule.mapQ S T up up_preserves).toLinearMap

private def quotientUpRestricted : QS →ₗ[ℤ] QNS := by
  letI := LieRingModule.compLieHom M twice
  letI := LieModule.compLieHom M twice
  letI := LieRingModule.compLieHom N twice
  letI := LieModule.compLieHom N twice
  have h : P ≤ PN.comap upRestricted := by
    intro m hm
    exact up_preserves hm
  exact (LieSubmodule.mapQ P PN upRestricted h).toLinearMap

example : compare (Submodule.Quotient.mk (1 : M)) = (Submodule.Quotient.mk (1 : M) : Q) :=
  LieSubmodule.restrictQuotientLinearEquiv_mk twice S (1 : M)

example : compare (Submodule.Quotient.mk (1 : M)) ≠ 0 := by
  rw [LieSubmodule.restrictQuotientLinearEquiv_mk]
  exact oneClass_ne_zero

example : compare (Submodule.Quotient.mk (3 : M)) = 0 := by
  rw [LieSubmodule.restrictQuotientLinearEquiv_mk]
  exact (Submodule.Quotient.mk_eq_zero S.toSubmodule).mpr three_mem

example : compare (sourceOne (Submodule.Quotient.mk (1 : M))) =
    (Submodule.Quotient.mk (2 : M) : Q) := by
  rw [sourceOne_mk]
  have h : (2 : ℤ) • (1 : M) = 2 := by decide
  rw [h]
  exact LieSubmodule.restrictQuotientLinearEquiv_mk twice S (2 : M)

example : compare (sourceOne (Submodule.Quotient.mk (1 : M))) ≠ 0 := by
  rw [sourceOne_mk]
  have h : (2 : ℤ) • (1 : M) = 2 := by decide
  rw [h, LieSubmodule.restrictQuotientLinearEquiv_mk]
  intro hz
  exact two_not_mem ((Submodule.Quotient.mk_eq_zero S.toSubmodule).mp hz)

example : compare.toLinearMap.comp sourceOne = originalTwo.comp compare.toLinearMap :=
  LieSubmodule.restrictQuotientLinearEquiv_action twice S (1 : ℤ)

example : compareFour = compareInside.trans compare :=
  LieSubmodule.restrictQuotientLinearEquiv_comp twice twice S

example : compareN.toLinearMap.comp quotientUpRestricted = quotientUp.comp compare.toLinearMap :=
  LieSubmodule.restrictQuotientLinearEquiv_naturality twice up S T up_preserves

example : compareN (quotientUpRestricted (Submodule.Quotient.mk (1 : M))) =
    (Submodule.Quotient.mk (ULift.up (1 : M)) : QN) := by
  change (Submodule.Quotient.mk (ULift.up (1 : M)) : QN) = _
  rfl

example : compareN (quotientUpRestricted (Submodule.Quotient.mk (1 : M))) ≠ 0 := by
  change (Submodule.Quotient.mk (ULift.up (1 : M)) : QN) ≠ 0
  intro h
  have hm := (Submodule.Quotient.mk_eq_zero T.toSubmodule).mp h
  change ∃ m ∈ S, up m = ULift.up (1 : M) at hm
  obtain ⟨m, hm, he⟩ := hm
  have he' : m = 1 := congrArg ULift.down he
  exact one_not_mem (he' ▸ hm)

example :
    ((LieSubmodule.envelopingRestrictQuotientIso twice S).hom).hom
        (Submodule.Quotient.mk (1 : M)) = (Submodule.Quotient.mk (1 : M) : Q) :=
  LieSubmodule.envelopingRestrictQuotientIso_hom_mk twice S (1 : M)

example :
    ((LieSubmodule.envelopingRestrictQuotientIso twice S).hom).hom
        (Submodule.Quotient.mk (1 : M)) ≠ 0 := by
  rw [LieSubmodule.envelopingRestrictQuotientIso_hom_mk]
  exact oneClass_ne_zero

end MathlibExtTest.LieQuotientRestrictionCoherence
