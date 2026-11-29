/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.Algebra.Lie.UniversalEnveloping.ModuleAction
public import MathlibExt.Algebra.Lie.ModuleULift
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# Nonfree torsion coefficients as enveloping-algebra modules

The Lie generator 1 acts on ZMod 6 by multiplication by 2. Its enveloping extension retains
that action, ground scalars, products and equivariant coefficient maps. The nonzero values
2 and 4 survive, whereas the generator 3 and ground scalar 6 kill the unit. The target of an
equivariant doubling map is a coefficient carrier in a higher universe. Native ModuleCat
receives the resulting enveloping-linear map without a freeness or flatness premise.
-/

@[expose] public section
noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace MathlibExtTest.UniversalEnvelopingModuleAction

private def twiceLie : ℤ →ₗ⁅ℤ⁆ ℤ where
  toLinearMap := (2 : ℤ) • LinearMap.id
  map_lie' := by
    intro x y
    simp only [LieRing.of_associative_ring_bracket, mul_comm, sub_self, map_zero]
    change (2 : ℤ) • (0 : ℤ) = 0
    exact smul_zero (2 : ℤ)

private abbrev M := ZMod 6
private abbrev N := ULift.{1} M
private abbrev U := UniversalEnvelopingAlgebra ℤ ℤ

private instance : LieRingModule ℤ M :=
  letI : LieRingModule ℤ M := LieRingModule.ofAssociativeModule
  LieRingModule.compLieHom M twiceLie

private instance : LieModule ℤ ℤ M := by
  letI : LieRingModule ℤ M := LieRingModule.ofAssociativeModule
  letI : LieModule ℤ ℤ M := LieModule.ofAssociativeModule
  exact LieModule.compLieHom M twiceLie

private def coefficientTwice : M →ₗ⁅ℤ,ℤ⁆ M where
  toLinearMap := (2 : ℤ) • LinearMap.id
  map_lie' := by
    intro x m
    change (2 : ℤ) • ((twiceLie x) • m) = (twiceLie x) • ((2 : ℤ) • m)
    rw [smul_smul, smul_smul, mul_comm]

private def liftedTwice : M →ₗ⁅ℤ,ℤ⁆ N :=
  (ULift.upLieModuleHom ℤ M ℤ).comp coefficientTwice

example : ⁅(1 : ℤ), (1 : M)⁆ = (2 : M) := by
  change (2 : ℤ) • (1 : M) = (2 : M)
  decide

example : LieModule.universalEnvelopingAction ℤ ℤ M
    (UniversalEnvelopingAlgebra.ι ℤ (1 : ℤ)) (1 : M) = (2 : M) := by
  rw [LieModule.universalEnvelopingAction_ι]
  change (2 : ℤ) • (1 : M) = (2 : M)
  decide

example :
    letI := LieModule.universalEnvelopingModule ℤ ℤ M
    (UniversalEnvelopingAlgebra.ι ℤ (3 : ℤ)) • (1 : M) = 0 := by
  rw [LieModule.universalEnvelopingModule_smul_ι]
  change (6 : ℤ) • (1 : M) = 0
  decide

example :
    letI := LieModule.universalEnvelopingModule ℤ ℤ M
    (algebraMap ℤ U (6 : ℤ)) • (1 : M) = 0 := by
  rw [LieModule.universalEnvelopingModule_smul_algebraMap]
  decide

example :
    letI := LieModule.universalEnvelopingModule ℤ ℤ M
    (algebraMap ℤ U (2 : ℤ)) • (1 : M) = (2 : M) := by
  rw [LieModule.universalEnvelopingModule_smul_algebraMap]
  decide

example :
    letI := LieModule.universalEnvelopingModule ℤ ℤ M
    (UniversalEnvelopingAlgebra.ι ℤ (1 : ℤ) * UniversalEnvelopingAlgebra.ι ℤ (1 : ℤ)) •
      (1 : M) = (4 : M) := by
  letI := LieModule.universalEnvelopingModule ℤ ℤ M
  rw [mul_smul, LieModule.universalEnvelopingModule_smul_ι,
    LieModule.universalEnvelopingModule_smul_ι]
  change (2 : ℤ) • ((2 : ℤ) • (1 : M)) = (4 : M)
  decide

example :
    letI := LieModule.universalEnvelopingModule ℤ ℤ M
    letI := LieModule.universalEnvelopingModule ℤ ℤ N
    (LieModuleHom.toUniversalEnvelopingLinearMap liftedTwice) (1 : M) =
      ULift.up (2 : M) := by
  change ULift.up ((2 : ℤ) • (1 : M)) = ULift.up (2 : M)
  decide

example :
    letI := LieModule.universalEnvelopingModule ℤ ℤ M
    letI := LieModule.universalEnvelopingModule ℤ ℤ N
    (LieModuleHom.toUniversalEnvelopingLinearMap liftedTwice)
      ((UniversalEnvelopingAlgebra.ι ℤ (1 : ℤ)) • (1 : M)) = ULift.up (4 : M) := by
  letI := LieModule.universalEnvelopingModule ℤ ℤ M
  letI := LieModule.universalEnvelopingModule ℤ ℤ N
  change liftedTwice ((UniversalEnvelopingAlgebra.ι ℤ (1 : ℤ)) • (1 : M)) = ULift.up (4 : M)
  rw [LieModule.universalEnvelopingModule_smul_ι]
  change ULift.up ((2 : ℤ) • ((2 : ℤ) • (1 : M))) = ULift.up (4 : M)
  decide

example :
    letI := LieModule.universalEnvelopingModule ℤ ℤ M
    letI := LieModule.universalEnvelopingModule ℤ ℤ N
    (LieModuleHom.universalEnvelopingHomEquiv (R := ℤ) (L := ℤ) (M := M) (N := N)).symm
      (LieModuleHom.toUniversalEnvelopingLinearMap liftedTwice) (1 : M) = ULift.up (2 : M) := by
  change ULift.up ((2 : ℤ) • (1 : M)) = ULift.up (2 : M)
  decide

example :
    letI := LieModule.universalEnvelopingModule ℤ ℤ N
    let g : N →ₗ⁅ℤ,ℤ⁆ N := LieModuleHom.ulift coefficientTwice
    let f : ModuleCat.of U N ⟶ ModuleCat.of U N :=
      ModuleCat.ofHom (LieModuleHom.toUniversalEnvelopingLinearMap g)
    f.hom (ULift.up (1 : M)) = ULift.up (2 : M) := by
  change ULift.up ((2 : ℤ) • (1 : M)) = ULift.up (2 : M)
  decide

example : LieModule.universalEnvelopingAction ℤ ℤ M
    (UniversalEnvelopingAlgebra.ι ℤ (1 : ℤ)) (1 : M) ≠ 0 := by
  rw [LieModule.universalEnvelopingAction_ι]
  change (2 : ℤ) • (1 : M) ≠ 0
  decide

end MathlibExtTest.UniversalEnvelopingModuleAction
