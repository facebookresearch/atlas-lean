/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.Algebra.Lie.QuotientIsomorphismCoherence
public import MathlibExt.Algebra.Lie.ModuleULift
public import Mathlib.Data.ZMod.Basic

/-!
# Nonzero first and third isomorphism coherence over ZMod 6

Postcomposing coefficient doubling by doubling sends the represented range vector 2 to 4.
The induced kernel-quotient map preserves the class of 1. The native third isomorphism for
the zero submodule inside the doubling kernel preserves that same nonzero class. A lifted
coefficient map satisfies the forward and inverse third-isomorphism squares in a higher
universe. Passing to the top submodule then kills the class through the actual quotient map.
-/

@[expose] public section
noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace MathlibExtTest.LieQuotientIsomorphismCoherence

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

private def twice : ℤ →ₗ⁅ℤ⁆ ℤ where
  toLinearMap := (2 : ℤ) • LinearMap.id
  map_lie' := by
    intro x y
    simp only [LieRing.of_associative_ring_bracket, mul_comm, sub_self, map_zero]
    change (2 : ℤ) • (0 : ℤ) = 0
    exact smul_zero (2 : ℤ)

private abbrev S := double.ker
private def quadruple := double.comp double
private abbrev Q2 := M ⧸ S
private abbrev Q4 := M ⧸ quadruple.ker

private theorem hK : S ≤ quadruple.ker.comap LieModuleHom.id := by
  intro m hm
  change double (double m) = 0
  have h : double m = 0 := hm
  rw [h, map_zero]

private def kernelMap : Q2 →ₗ⁅ℤ,ℤ⁆ Q4 :=
  LieSubmodule.mapQ S quadruple.ker LieModuleHom.id hK

private theorem kernelMap_mk (m : M) : kernelMap (LieSubmodule.Quotient.mk' S m) =
    LieSubmodule.Quotient.mk' quadruple.ker m := rfl

private theorem one_not_mem : (1 : M) ∉ S := by
  change ¬ ((2 : ℤ) • (1 : M) = 0)
  decide

private theorem three_mem : (3 : M) ∈ S := by
  change (2 : ℤ) • (3 : M) = 0
  decide

private def up : M →ₗ⁅ℤ,ℤ⁆ N := ULift.upLieModuleHom ℤ M ℤ
private abbrev T := S.map up
private abbrev A := (⊥ : LieSubmodule ℤ ℤ M)
private abbrev A' := (⊥ : LieSubmodule ℤ ℤ N)
private abbrev QQ := (M ⧸ A) ⧸ S.map (LieSubmodule.Quotient.mk' A)
private abbrev QN := N ⧸ T
private abbrev QQN := (N ⧸ A') ⧸ T.map (LieSubmodule.Quotient.mk' A')

private theorem hA : A ≤ A'.comap up := by
  intro m hm
  change up m = 0
  have h : m = 0 := hm
  rw [h, map_zero]

private theorem hS : S ≤ T.comap up := by
  intro m hm
  exact ⟨m, hm, rfl⟩

private def lowMap : Q2 →ₗ⁅ℤ,ℤ⁆ QN := LieSubmodule.mapQ S T up hS
private def bottomMap := LieSubmodule.mapQ A A' up hA
private def doubleMap : QQ →ₗ⁅ℤ,ℤ⁆ QQN :=
  LieSubmodule.mapQ (S.map (LieSubmodule.Quotient.mk' A))
    (T.map (LieSubmodule.Quotient.mk' A')) bottomMap
      (LieSubmodule.mapQ_preserves_quotient_image up A S A' T hA hS)

private def third := LieSubmodule.quotientQuotientEquivQuotient A S bot_le
private def thirdN := LieSubmodule.quotientQuotientEquivQuotient A' T bot_le
private def doubleClass (m : M) : QQ :=
  LieSubmodule.Quotient.mk' (S.map (LieSubmodule.Quotient.mk' A))
    (LieSubmodule.Quotient.mk' A m)

private def doubleRestricted := LieModuleHom.restrictLieHom twice double
private abbrev topImage := (⊤ : LieSubmodule ℤ ℤ M).map (LieSubmodule.Quotient.mk' A)
private theorem hTopImage : S.map (LieSubmodule.Quotient.mk' A) ≤
    topImage.comap LieModuleHom.id := by
  intro q hq
  obtain ⟨m, hm, he⟩ := hq
  exact ⟨m, LieSubmodule.mem_top m, he⟩

private def firstRestricted : Q2 ≃ₗ[ℤ] double.range := by
  letI := LieRingModule.compLieHom M twice
  letI := LieModule.compLieHom M twice
  exact (LieModuleHom.quotKerEquivRange doubleRestricted).toLinearEquiv

example : (LieModuleHom.rangeCompMap double double).comp
    (LieModuleHom.quotKerEquivRange double).toLieModuleHom =
      (LieModuleHom.quotKerEquivRange quadruple).toLieModuleHom.comp kernelMap :=
  LieModuleHom.quotKerEquivRange_comp_naturality double double

example :
    (LieModuleHom.rangeCompMap double double
      (LieModuleHom.quotKerEquivRange double (LieSubmodule.Quotient.mk' S (1 : M))) : M) = 4 := by
  rw [LieModuleHom.quotKerEquivRange_comp_mk]
  change (2 : ℤ) • ((2 : ℤ) • (1 : M)) = (4 : M)
  decide

example :
    (LieModuleHom.rangeCompMap double double
      (LieModuleHom.quotKerEquivRange double (LieSubmodule.Quotient.mk' S (1 : M))) : M) ≠ 0 := by
  rw [LieModuleHom.quotKerEquivRange_comp_mk]
  change ¬ ((2 : ℤ) • ((2 : ℤ) • (1 : M)) = 0)
  decide

example : kernelMap (LieSubmodule.Quotient.mk' S (1 : M)) ≠ 0 := by
  rw [kernelMap_mk]
  intro h
  have hz := (LieSubmodule.Quotient.mk_eq_zero quadruple.ker).mp h
  change (2 : ℤ) • ((2 : ℤ) • (1 : M)) = 0 at hz
  exact (by decide : ¬ ((2 : ℤ) • ((2 : ℤ) • (1 : M)) = 0)) hz

example : kernelMap (LieSubmodule.Quotient.mk' S (3 : M)) = 0 := by
  rw [(LieSubmodule.Quotient.mk_eq_zero S).mpr three_mem, map_zero]

example : third (doubleClass (1 : M)) = LieSubmodule.Quotient.mk' S (1 : M) :=
  LieSubmodule.quotientQuotientEquivQuotient_mk_mk A S bot_le (1 : M)

example : third (doubleClass (1 : M)) ≠ 0 := by
  have h := LieSubmodule.quotientQuotientEquivQuotient_mk_mk A S bot_le (1 : M)
  intro hz
  have hq : LieSubmodule.Quotient.mk' S (1 : M) = 0 := h.symm.trans hz
  exact one_not_mem ((LieSubmodule.Quotient.mk_eq_zero S).mp hq)

example : lowMap.comp third.toLieModuleHom = thirdN.toLieModuleHom.comp doubleMap :=
  LieSubmodule.quotientQuotientEquivQuotient_naturality up A S A' T
    bot_le bot_le hA hS

example : thirdN.symm.toLieModuleHom.comp lowMap = doubleMap.comp third.symm.toLieModuleHom :=
  LieSubmodule.quotientQuotientEquivQuotient_symm_naturality up A S A' T
    bot_le bot_le hA hS

example : thirdN (doubleMap (doubleClass (1 : M))) =
    LieSubmodule.Quotient.mk' T (ULift.up (1 : M)) := rfl

example : thirdN (doubleMap (doubleClass (1 : M))) ≠ 0 := by
  change LieSubmodule.Quotient.mk' T (ULift.up (1 : M)) ≠ 0
  intro h
  have hm := (LieSubmodule.Quotient.mk_eq_zero T).mp h
  change ∃ m ∈ S, up m = ULift.up (1 : M) at hm
  obtain ⟨m, hm, he⟩ := hm
  have he' : m = 1 := congrArg ULift.down he
  exact one_not_mem (he' ▸ hm)

example :
    (LieSubmodule.mapQ S (⊤ : LieSubmodule ℤ ℤ M) LieModuleHom.id le_top).comp
        third.toLieModuleHom =
      (LieSubmodule.quotientQuotientEquivQuotient A ⊤ bot_le).toLieModuleHom.comp
        (LieSubmodule.mapQ (S.map (LieSubmodule.Quotient.mk' A))
          topImage LieModuleHom.id hTopImage) :=
  LieSubmodule.quotientQuotientEquivQuotient_tower A S ⊤ bot_le le_top

example :
    LieSubmodule.mapQ S (⊤ : LieSubmodule ℤ ℤ M) LieModuleHom.id le_top
      (third (doubleClass (1 : M))) = 0 := by
  change LieSubmodule.Quotient.mk' (⊤ : LieSubmodule ℤ ℤ M) (1 : M) = 0
  exact (LieSubmodule.Quotient.mk_eq_zero ⊤).mpr (LieSubmodule.mem_top (1 : M))

example : firstRestricted = (LieModuleHom.quotKerEquivRange double).toLinearEquiv :=
  LieModuleHom.quotKerEquivRange_restrictLieHom twice double

end MathlibExtTest.LieQuotientIsomorphismCoherence
