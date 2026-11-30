/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.Algebra.Lie.UniversalEnveloping.CoefficientTransport
public import MathlibExt.Algebra.Category.ModuleCat.UliftRestrictionNaturality
public import MathlibExt.Algebra.Lie.ModuleULift
public import Mathlib.Data.ZMod.Basic

/-!
# Coefficient change along a nonidentity Lie map

The map x -> 2x intertwines the doubled integer action on ZMod 6 with the ordinary action on
its lifted carrier. The corresponding enveloping-linear map uses native restriction along
U(x -> 2x). The values 1 and 2 survive and the generator 3 kills the unit. Native coefficient
restriction and the generic restriction-lift comparison retain these values in higher worlds.
-/

@[expose] public section
noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace MathlibExtTest.EnvelopingCoefficientTransport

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

private instance (priority := 2000) : LieRingModule ℤ N :=
  LieRingModule.ofAssociativeModule
private instance (priority := 2000) : LieModule ℤ ℤ N :=
  LieModule.ofAssociativeModule

private def inclusion : M →ₗ[ℤ] N :=
  (ULift.moduleEquiv : N ≃ₗ[ℤ] M).symm.toLinearMap

private theorem inclusion_lie (x : ℤ) (m : M) :
    inclusion ⁅x, m⁆ = ⁅twiceLie x, inclusion m⁆ := rfl

example : ⁅(1 : ℤ), (1 : M)⁆ = (2 : M) := by
  change (2 : ℤ) • (1 : M) = (2 : M)
  decide

example : ⁅(1 : ℤ), (ULift.up (1 : M) : N)⁆ = ULift.up (1 : M) := by
  change ULift.up ((1 : ℤ) • (1 : M)) = ULift.up (1 : M)
  decide

example : UniversalEnvelopingAlgebra.map ℤ twiceLie
    (UniversalEnvelopingAlgebra.ι ℤ (1 : ℤ)) =
      UniversalEnvelopingAlgebra.ι ℤ (2 : ℤ) := by
  rw [UniversalEnvelopingAlgebra.map_ι]
  rfl

example :
    letI := LieModule.universalEnvelopingModule ℤ ℤ M
    letI := LieModule.universalEnvelopingModule ℤ ℤ N
    letI : Module U N := Module.compHom N (UniversalEnvelopingAlgebra.map ℤ twiceLie).toRingHom
    (LieHom.toRestrictedEnvelopingLinearMap twiceLie inclusion inclusion_lie) (1 : M) =
      ULift.up (1 : M) := rfl

example :
    letI := LieModule.universalEnvelopingModule ℤ ℤ M
    letI := LieModule.universalEnvelopingModule ℤ ℤ N
    letI : Module U N := Module.compHom N (UniversalEnvelopingAlgebra.map ℤ twiceLie).toRingHom
    (LieHom.toRestrictedEnvelopingLinearMap twiceLie inclusion inclusion_lie)
      ((UniversalEnvelopingAlgebra.ι ℤ (1 : ℤ)) • (1 : M)) = ULift.up (2 : M) := by
  letI := LieModule.universalEnvelopingModule ℤ ℤ M
  letI := LieModule.universalEnvelopingModule ℤ ℤ N
  letI : Module U N := Module.compHom N (UniversalEnvelopingAlgebra.map ℤ twiceLie).toRingHom
  change inclusion ((UniversalEnvelopingAlgebra.ι ℤ (1 : ℤ)) • (1 : M)) = ULift.up (2 : M)
  rw [LieModule.universalEnvelopingModule_smul_ι]
  change ULift.up ((2 : ℤ) • (1 : M)) = ULift.up (2 : M)
  decide

example :
    letI := LieModule.universalEnvelopingModule ℤ ℤ M
    letI := LieModule.universalEnvelopingModule ℤ ℤ N
    letI : Module U N := Module.compHom N (UniversalEnvelopingAlgebra.map ℤ twiceLie).toRingHom
    (LieHom.toRestrictedEnvelopingLinearMap twiceLie inclusion inclusion_lie)
      ((UniversalEnvelopingAlgebra.ι ℤ (3 : ℤ)) • (1 : M)) = 0 := by
  letI := LieModule.universalEnvelopingModule ℤ ℤ M
  letI := LieModule.universalEnvelopingModule ℤ ℤ N
  letI : Module U N := Module.compHom N (UniversalEnvelopingAlgebra.map ℤ twiceLie).toRingHom
  change inclusion ((UniversalEnvelopingAlgebra.ι ℤ (3 : ℤ)) • (1 : M)) = 0
  rw [LieModule.universalEnvelopingModule_smul_ι]
  change ULift.up ((6 : ℤ) • (1 : M)) = ULift.up (0 : M)
  decide

example :
    letI := LieModule.universalEnvelopingModule ℤ ℤ M
    letI := LieModule.universalEnvelopingModule ℤ ℤ N
    letI : Module U N := Module.compHom N (UniversalEnvelopingAlgebra.map ℤ twiceLie).toRingHom
    (LieHom.ofRestrictedEnvelopingLinearMap twiceLie
      (LieHom.toRestrictedEnvelopingLinearMap twiceLie inclusion inclusion_lie)) (1 : M) =
      ULift.up (1 : M) := rfl

example :
    letI := LieModule.universalEnvelopingModule ℤ ℤ M
    letI := LieModule.universalEnvelopingModule ℤ ℤ N
    let E := LieHom.restrictedEnvelopingHomEquiv (R := ℤ) (L := ℤ) (L' := ℤ)
      (M := M) (N := N) twiceLie
    letI : Module U N := Module.compHom N (UniversalEnvelopingAlgebra.map ℤ twiceLie).toRingHom
    E.symm (LieHom.toRestrictedEnvelopingLinearMap twiceLie inclusion inclusion_lie)
      (1 : M) = ULift.up (1 : M) := rfl

example :
    letI := LieModule.universalEnvelopingModule ℤ ℤ N
    let X := ModuleCat.of U N
    (((ModuleCat.restrictScalars (UniversalEnvelopingAlgebra.map ℤ twiceLie).toRingHom).obj X).smul
      (UniversalEnvelopingAlgebra.ι ℤ (1 : ℤ))).asHom (ULift.up (1 : M)) = ULift.up (2 : M) := by
  letI := LieModule.universalEnvelopingModule ℤ ℤ N
  change ((ModuleCat.of U N).smul
    (UniversalEnvelopingAlgebra.map ℤ twiceLie (UniversalEnvelopingAlgebra.ι ℤ (1 : ℤ)))).asHom
      (ULift.up (1 : M) : N) = ULift.up (2 : M)
  have h := UniversalEnvelopingAlgebra.map_ι ℤ twiceLie (1 : ℤ)
  have hv := congrArg (fun a : U => ((ModuleCat.of U N).smul a).asHom
    (ULift.up (1 : M) : N)) h
  rw [hv]
  change (UniversalEnvelopingAlgebra.ι ℤ (twiceLie 1)) • (ULift.up (1 : M) : N) =
    ULift.up (2 : M)
  rw [LieModule.universalEnvelopingModule_smul_ι]
  change ULift.up ((2 : ℤ) • (1 : M)) = ULift.up (2 : M)
  decide

example :
    letI := LieModule.universalEnvelopingModule ℤ ℤ N
    let X := ModuleCat.of U N
    (((ModuleCat.restrictScalarsUliftIso
      (UniversalEnvelopingAlgebra.map ℤ twiceLie).toRingHom).hom.app X).hom)
        (ULift.up (ULift.up (2 : M)) : ULift.{2} N) =
      ULift.up (ULift.up (2 : M)) := rfl

example :
    letI := LieModule.universalEnvelopingModule ℤ ℤ M
    letI := LieModule.universalEnvelopingModule ℤ ℤ N
    letI : Module U N := Module.compHom N (UniversalEnvelopingAlgebra.map ℤ twiceLie).toRingHom
    (LieHom.toRestrictedEnvelopingLinearMap twiceLie inclusion inclusion_lie) (1 : M) ≠ 0 := by
  change ULift.up (1 : M) ≠ (0 : N)
  decide

end MathlibExtTest.EnvelopingCoefficientTransport
