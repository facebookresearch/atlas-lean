/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.Algebra.Lie.UniversalEnveloping.Coinvariants
public import Mathlib.Data.ZMod.Basic

/-!
# Surviving and dying coinvariant classes over ZMod 6

For the doubled integer action, reduction modulo 2 is an actual equivariant map to trivial
coefficients. Its descent detects a nonzero coinvariant class of 1. The class of 2 vanishes,
the unit preserves the class of 1 and every Lie generator kills it. Changing the Lie map to
x -> 2x while lifting coefficients into the ordinary integer action sends this surviving
class to zero in a higher coefficient universe.
-/

@[expose] public section
noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace MathlibExtTest.LieCoinvariant

private abbrev M := ZMod 6
private abbrev N := ULift.{1} M
private abbrev V := TrivialLieModule ℤ ℤ (ZMod 2)
private abbrev U := UniversalEnvelopingAlgebra ℤ ℤ

private def twiceLie : ℤ →ₗ⁅ℤ⁆ ℤ where
  toLinearMap := (2 : ℤ) • LinearMap.id
  map_lie' := by
    intro x y
    simp only [LieRing.of_associative_ring_bracket, mul_comm, sub_self, map_zero]
    change (2 : ℤ) • (0 : ℤ) = 0
    exact smul_zero (2 : ℤ)

private instance : LieRingModule ℤ M :=
  letI : LieRingModule ℤ M := LieRingModule.ofAssociativeModule
  LieRingModule.compLieHom M twiceLie

private instance : LieModule ℤ ℤ M := by
  letI : LieRingModule ℤ M := LieRingModule.ofAssociativeModule
  letI : LieModule ℤ ℤ M := LieModule.ofAssociativeModule
  exact LieModule.compLieHom M twiceLie

private instance (priority := 2000) : LieRingModule ℤ N := LieRingModule.ofAssociativeModule
private instance (priority := 2000) : LieModule ℤ ℤ N := LieModule.ofAssociativeModule

private abbrev Q := LieModule.Coinvariants ℤ ℤ M
private abbrev QN := LieModule.Coinvariants ℤ ℤ N

private abbrev cast2 := ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2)

private def reduce2 : M →ₗ⁅ℤ,ℤ⁆ V where
  toLinearMap := by
    let reduction : M →ₗ[ℤ] ZMod 2 :=
      { toFun := cast2
        map_add' := cast2.map_add
        map_smul' := by
          intro z m
          change cast2 (z • m) = z • cast2 m
          exact map_zsmul cast2.toAddMonoidHom z m }
    exact (TrivialLieModule.equiv ℤ ℤ (ZMod 2)).symm.toLinearMap.comp reduction
  map_lie' := by
    intro x m
    apply (TrivialLieModule.equiv ℤ ℤ (ZMod 2)).injective
    rw [trivial_lie_zero ℤ V x]
    change cast2 (((2 : ℤ) • x) • m) = 0
    rw [map_zsmul]
    simp [zsmul_eq_mul, show (2 : ZMod 2) = 0 by decide]

private def double : M →ₗ⁅ℤ,ℤ⁆ M where
  toLinearMap := (2 : ℤ) • LinearMap.id
  map_lie' := by
    intro x m
    change (2 : ℤ) • ⁅x, m⁆ = ⁅x, (2 : ℤ) • m⁆
    exact (lie_smul (2 : ℤ) x m).symm

private def up : M →ₗ[ℤ] N :=
  (ULift.moduleEquiv : N ≃ₗ[ℤ] M).symm.toLinearMap

private theorem up_lie (x : ℤ) (m : M) : up ⁅x, m⁆ = ⁅twiceLie x, up m⁆ := rfl

private theorem oneClass_ne_zero : LieModule.coinvariantProjection ℤ ℤ M (1 : M) ≠ 0 := by
  intro h
  have e := congrArg (LieModule.coinvariantLift reduce2) h
  rw [LieModule.coinvariantLift_projection, map_zero] at e
  have e' := congrArg (TrivialLieModule.equiv ℤ ℤ (ZMod 2)) e
  change cast2 (1 : M) = (0 : ZMod 2) at e'
  rw [map_one] at e'
  exact (show (1 : ZMod 2) ≠ 0 by decide) e'

private theorem twoClass_zero : LieModule.coinvariantProjection ℤ ℤ M (2 : M) = 0 := by
  have h : LieModule.coinvariantProjection ℤ ℤ M ⁅(1 : ℤ), (1 : M)⁆ = 0 := by
    rw [(LieModule.coinvariantProjection ℤ ℤ M).map_lie]
    exact trivial_lie_zero ℤ Q 1 _
  have e : ⁅(1 : ℤ), (1 : M)⁆ = (2 : M) := by
    change (2 : ℤ) • (1 : M) = 2
    decide
  rwa [e] at h

private theorem targetOneClass_zero :
    LieModule.coinvariantProjection ℤ ℤ N (ULift.up (1 : M)) = 0 := by
  have h : LieModule.coinvariantProjection ℤ ℤ N ⁅(1 : ℤ), (ULift.up (1 : M) : N)⁆ = 0 := by
    rw [(LieModule.coinvariantProjection ℤ ℤ N).map_lie]
    exact trivial_lie_zero ℤ QN 1 _
  have e : ⁅(1 : ℤ), (ULift.up (1 : M) : N)⁆ = ULift.up (1 : M) := by
    change ULift.up ((1 : ℤ) • (1 : M)) = ULift.up (1 : M)
    decide
  rwa [e] at h

example : LieModule.coinvariantLift reduce2
    (LieModule.coinvariantProjection ℤ ℤ M (1 : M)) =
      (TrivialLieModule.equiv ℤ ℤ (ZMod 2)).symm (1 : ZMod 2) := by
  rw [LieModule.coinvariantLift_projection]
  apply (TrivialLieModule.equiv ℤ ℤ (ZMod 2)).injective
  change cast2 (1 : M) = (1 : ZMod 2)
  exact map_one cast2

example : LieModule.coinvariantProjection ℤ ℤ M (1 : M) ≠ 0 := oneClass_ne_zero

example : LieModule.coinvariantProjection ℤ ℤ M (2 : M) = 0 := twoClass_zero

example : LieModule.coinvariantProjection ℤ ℤ M (3 : M) =
    LieModule.coinvariantProjection ℤ ℤ M (1 : M) := by
  have e : (3 : M) = 1 + 2 := by decide
  rw [e, map_add, twoClass_zero, add_zero]

example : LieModule.coinvariantMap double
    (LieModule.coinvariantProjection ℤ ℤ M (1 : M)) = 0 := by
  rw [LieModule.coinvariantMap_projection]
  have e : double (1 : M) = 2 := by
    change (2 : ℤ) • (1 : M) = 2
    decide
  rw [e]
  exact twoClass_zero

example : LieModule.coinvariantMap double = 0 := by
  apply LieModuleHom.ext
  intro q
  obtain ⟨m, rfl⟩ := LieModule.coinvariantProjection_surjective ℤ ℤ M q
  change LieModule.coinvariantProjection ℤ ℤ M ⁅(1 : ℤ), m⁆ = 0
  rw [(LieModule.coinvariantProjection ℤ ℤ M).map_lie]
  exact trivial_lie_zero ℤ Q 1 _

example : LieModule.universalEnvelopingAction ℤ ℤ Q (1 : U)
    (LieModule.coinvariantProjection ℤ ℤ M (1 : M)) =
      LieModule.coinvariantProjection ℤ ℤ M (1 : M) := by
  rw [LieModule.coinvariantAction_eq_augmentation, map_one, one_smul]

example : LieModule.universalEnvelopingAction ℤ ℤ Q (1 : U)
    (LieModule.coinvariantProjection ℤ ℤ M (1 : M)) ≠ 0 := by
  rw [LieModule.coinvariantAction_eq_augmentation, map_one, one_smul]
  exact oneClass_ne_zero

example : LieModule.universalEnvelopingAction ℤ ℤ Q (UniversalEnvelopingAlgebra.ι ℤ (1 : ℤ))
    (LieModule.coinvariantProjection ℤ ℤ M (1 : M)) = 0 := by
  rw [LieModule.coinvariantAction_eq_augmentation, UniversalEnvelopingAlgebra.augmentation_ι,
    zero_smul]

example : LieModule.coinvariantProjection ℤ ℤ M
    (LieModule.universalEnvelopingAction ℤ ℤ M (UniversalEnvelopingAlgebra.ι ℤ (1 : ℤ))
      (1 : M)) = 0 := by
  rw [LieModule.coinvariantProjection_action, UniversalEnvelopingAlgebra.augmentation_ι,
    zero_smul]

example :
    letI := LieModule.universalEnvelopingModule ℤ ℤ M
    letI := LieModule.universalEnvelopingModule ℤ ℤ Q
    LieSubmodule.envelopingQuotientEquiv
      ⁅(⊤ : LieIdeal ℤ ℤ), (⊤ : LieSubmodule ℤ ℤ M)⁆
        (Submodule.Quotient.mk (1 : M)) ≠ 0 := by
  letI := LieModule.universalEnvelopingModule ℤ ℤ M
  letI := LieModule.universalEnvelopingModule ℤ ℤ Q
  rw [LieModule.envelopingCoinvariantEquiv_mk]
  exact oneClass_ne_zero

example :
    letI := LieModule.universalEnvelopingModule ℤ ℤ Q
    letI := LieModule.universalEnvelopingModule ℤ ℤ QN
    letI : Module U QN := Module.compHom QN (UniversalEnvelopingAlgebra.map ℤ twiceLie).toRingHom
    LieHom.restrictedCoinvariantMap twiceLie up up_lie
      (LieModule.coinvariantProjection ℤ ℤ M (1 : M)) = 0 := by
  letI := LieModule.universalEnvelopingModule ℤ ℤ Q
  letI := LieModule.universalEnvelopingModule ℤ ℤ QN
  letI : Module U QN := Module.compHom QN (UniversalEnvelopingAlgebra.map ℤ twiceLie).toRingHom
  rw [LieHom.restrictedCoinvariantMap_projection]
  exact targetOneClass_zero

end MathlibExtTest.LieCoinvariant
