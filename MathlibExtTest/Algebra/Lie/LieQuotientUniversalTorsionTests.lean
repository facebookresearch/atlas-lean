/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.Algebra.Lie.QuotientHom
public import MathlibExt.Algebra.Lie.QuotientIsomorphisms
public import MathlibExt.Algebra.Lie.UniversalEnveloping.QuotientNaturality
public import MathlibExt.Algebra.Lie.ModuleULift
public import Mathlib.Data.ZMod.Basic

/-!
# Genuine quotient descent and Hom kernels over ZMod 6

The equivariant doubling map has kernel containing 3 and excluding 1. Descent sends the
surviving quotient class of 1 to 2, and its negative to 4. The actual first isomorphism lands
in the range of doubling. Restriction-kernel Hom descent and quotient maps into a higher
coefficient universe retain these same values.
-/

@[expose] public section
noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace MathlibExtTest.LieQuotientUniversal

private abbrev M := ZMod 6
private abbrev N := ULift.{1} M
private instance : LieRingModule ℤ M := LieRingModule.ofAssociativeModule
private instance : LieModule ℤ ℤ M := LieModule.ofAssociativeModule

private def double : M →ₗ⁅ℤ,ℤ⁆ M where
  toLinearMap := (2 : ℤ) • LinearMap.id
  map_lie' := by
    intro x m
    change (2 : ℤ) • ⁅x, m⁆ = ⁅x, (2 : ℤ) • m⁆
    exact (lie_smul (2 : ℤ) x m).symm

private abbrev S := double.ker

private theorem one_not_mem : (1 : M) ∉ S := by
  change ¬ ((2 : ℤ) • (1 : M) = 0)
  decide

private theorem three_mem : (3 : M) ∈ S := by
  change (2 : ℤ) • (3 : M) = 0
  decide

private theorem double_preserves : S ≤ S.comap double := by
  intro m hm
  change double (double m) = 0
  have h : double m = 0 := hm
  rw [h, map_zero]

private def kernelDouble : (LieSubmodule.restrictionMap (N := M) S).ker :=
  ⟨double, (LieSubmodule.mem_restrictionMap_ker S double).mpr le_rfl⟩

private def up : M →ₗ⁅ℤ,ℤ⁆ N := ULift.upLieModuleHom ℤ M ℤ
private abbrev T := S.map up
private theorem up_preserves : S ≤ T.comap up := by
  intro m hm
  exact ⟨m, hm, rfl⟩

example : (LieSubmodule.Quotient.mk' S (1 : M) : M ⧸ S) ≠ 0 := by
  intro h
  exact one_not_mem ((LieSubmodule.Quotient.mk_eq_zero S).mp h)

example : LieSubmodule.liftQ S double le_rfl (LieSubmodule.Quotient.mk' S (1 : M)) = 2 := by
  rw [LieSubmodule.liftQ_mk]
  change (2 : ℤ) • (1 : M) = 2
  decide

example : LieSubmodule.liftQ S double le_rfl (LieSubmodule.Quotient.mk' S (-1 : M)) = 4 := by
  rw [LieSubmodule.liftQ_mk]
  change (2 : ℤ) • (-1 : M) = 4
  decide

example : LieSubmodule.liftQ S double le_rfl (LieSubmodule.Quotient.mk' S (3 : M)) = 0 := by
  rw [LieSubmodule.liftQ_mk]
  exact three_mem

example : Function.Injective (LieSubmodule.liftQ S double le_rfl) := by
  apply (LieModuleHom.ker_eq_bot _).mp
  rw [LieSubmodule.liftQ_ker]
  exact (LieSubmodule.Quotient.map_mk'_eq_bot_le S S).mpr le_rfl

example :
    (LieModuleHom.quotKerEquivRange double (LieSubmodule.Quotient.mk' S (1 : M)) : M) = 2 := by
  rw [LieModuleHom.quotKerEquivRange_mk]
  change (2 : ℤ) • (1 : M) = 2
  decide

example :
    (LieModuleHom.quotKerEquivRange double (LieSubmodule.Quotient.mk' S (1 : M)) : M) ≠ 0 := by
  rw [LieModuleHom.quotKerEquivRange_mk]
  change ¬ ((2 : ℤ) • (1 : M) = 0)
  decide

example : (LieSubmodule.quotientHomLinearEquiv S).symm kernelDouble
    (LieSubmodule.Quotient.mk' S (1 : M)) = 2 := by
  rw [LieSubmodule.quotientHomLinearEquiv_symm_mk]
  change (2 : ℤ) • (1 : M) = 2
  decide

example : (LieSubmodule.quotientHomLinearEquiv S).symm ((2 : ℤ) • kernelDouble)
    (LieSubmodule.Quotient.mk' S (1 : M)) = 4 := by
  rw [LieSubmodule.quotientHomLinearEquiv_symm_mk]
  change (2 : ℤ) • ((2 : ℤ) • (1 : M)) = 4
  decide

example : LieSubmodule.mapQ S S double double_preserves (LieSubmodule.Quotient.mk' S (1 : M)) =
    LieSubmodule.Quotient.mk' S (2 : M) := by
  rw [LieSubmodule.mapQ_mk]
  congr 1
  change (2 : ℤ) • (1 : M) = 2
  decide

example : LieSubmodule.mapQ S S double double_preserves
    (LieSubmodule.mapQ S S double double_preserves (LieSubmodule.Quotient.mk' S (1 : M))) =
      LieSubmodule.Quotient.mk' S (4 : M) := by
  rw [LieSubmodule.mapQ_mk, LieSubmodule.mapQ_mk]
  congr 1
  change (2 : ℤ) • ((2 : ℤ) • (1 : M)) = 4
  decide

example : LieSubmodule.mapQ S T up up_preserves (LieSubmodule.Quotient.mk' S (1 : M)) =
    LieSubmodule.Quotient.mk' T (ULift.up (1 : M)) :=
  LieSubmodule.mapQ_mk S T up up_preserves (1 : M)

example : LieSubmodule.mapQ S T up up_preserves
    (LieSubmodule.Quotient.mk' S (1 : M)) ≠ 0 := by
  rw [LieSubmodule.mapQ_mk]
  intro h
  have hm := (LieSubmodule.Quotient.mk_eq_zero T).mp h
  change ∃ m ∈ S, up m = ULift.up (1 : M) at hm
  obtain ⟨m, hm, he⟩ := hm
  have he' : m = 1 := congrArg ULift.down he
  exact one_not_mem (he' ▸ hm)

example : LieModuleHom.quotKerEquivOfSurjective (LieSubmodule.Quotient.mk' S)
    (LieSubmodule.Quotient.surjective_mk' S)
      (LieSubmodule.Quotient.mk' (LieSubmodule.Quotient.mk' S).ker (1 : M)) =
        LieSubmodule.Quotient.mk' S (1 : M) :=
  LieModuleHom.quotKerEquivOfSurjective_mk _ _ (1 : M)

example : LieSubmodule.quotientQuotientEquivQuotient (⊥ : LieSubmodule ℤ ℤ M) S bot_le
    (LieSubmodule.Quotient.mk' (S.map (LieSubmodule.Quotient.mk' ⊥))
      (LieSubmodule.Quotient.mk' ⊥ (1 : M))) = LieSubmodule.Quotient.mk' S (1 : M) :=
  LieSubmodule.quotientQuotientEquivQuotient_mk_mk ⊥ S bot_le (1 : M)

example : LieSubmodule.quotientQuotientEquivQuotient (⊥ : LieSubmodule ℤ ℤ M) S bot_le
    (LieSubmodule.Quotient.mk' (S.map (LieSubmodule.Quotient.mk' ⊥))
      (LieSubmodule.Quotient.mk' ⊥ (1 : M))) ≠ 0 := by
  rw [LieSubmodule.quotientQuotientEquivQuotient_mk_mk]
  intro h
  exact one_not_mem ((LieSubmodule.Quotient.mk_eq_zero S).mp h)

example : LieSubmodule.quotientQuotientEquivQuotient (⊥ : LieSubmodule ℤ ℤ M) S bot_le
    (LieSubmodule.Quotient.mk' (S.map (LieSubmodule.Quotient.mk' ⊥))
      (LieSubmodule.Quotient.mk' ⊥ (3 : M))) = 0 := by
  rw [LieSubmodule.quotientQuotientEquivQuotient_mk_mk]
  exact (LieSubmodule.Quotient.mk_eq_zero S).mpr three_mem

example :
    letI := LieModule.universalEnvelopingModule ℤ ℤ M
    letI := LieModule.universalEnvelopingModule ℤ ℤ (M ⧸ S)
    letI := LieModule.universalEnvelopingModule ℤ ℤ double.range
    (LieModuleEquiv.toUniversalEnvelopingLinearEquiv (LieModuleHom.quotKerEquivRange double))
        (LieSubmodule.envelopingQuotientEquiv S (Submodule.Quotient.mk (1 : M))) =
      ⟨double 1, LieModuleHom.mem_range.mpr ⟨1, rfl⟩⟩ := by
  letI := LieModule.universalEnvelopingModule ℤ ℤ M
  letI := LieModule.universalEnvelopingModule ℤ ℤ (M ⧸ S)
  letI := LieModule.universalEnvelopingModule ℤ ℤ double.range
  exact LieSubmodule.envelopingQuotientEquiv_first_mk double (1 : M)

end MathlibExtTest.LieQuotientUniversal
