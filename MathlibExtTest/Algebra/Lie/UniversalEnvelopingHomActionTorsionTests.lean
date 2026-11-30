/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.Algebra.Lie.UniversalEnveloping.HomModuleAction
public import MathlibExt.Algebra.Lie.ModuleULift
public import Mathlib.Data.ZMod.Basic

/-!
# Antipode signs on nonfree coefficient Hom modules

The source action on ZMod 6 is doubled, and the target is a higher-universe coefficient with
its ordinary action. On the inclusion map the Hom generator has value 1-2=-1=5, which is
nonzero and differs from +1. Ground scalar 2 has value 2. The actual Hopf action, evaluation,
currying and coefficient transport retain those values without free or flat module premises.
-/

@[expose] public section
noncomputable section

open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing

namespace MathlibExtTest.UniversalEnvelopingHomAction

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
private abbrev H := M →ₗ[ℤ] N

private instance : LieRingModule ℤ M :=
  letI : LieRingModule ℤ M := LieRingModule.ofAssociativeModule
  LieRingModule.compLieHom M twiceLie
private instance : LieModule ℤ ℤ M := by
  letI : LieRingModule ℤ M := LieRingModule.ofAssociativeModule
  letI : LieModule ℤ ℤ M := LieModule.ofAssociativeModule
  exact LieModule.compLieHom M twiceLie
private instance (priority := 2000) : LieRingModule ℤ N := LieRingModule.ofAssociativeModule
private instance (priority := 2000) : LieModule ℤ ℤ N := LieModule.ofAssociativeModule

private def inclusion : H := (ULift.moduleEquiv : N ≃ₗ[ℤ] M).symm.toLinearMap
private def value (f : H) : M := (f (1 : M)).down
private def ρ := LieModule.universalEnvelopingAction ℤ ℤ M
private def σ := LieModule.universalEnvelopingAction ℤ ℤ N

private theorem primitiveValue :
    value (HopfAlgebra.homRepresentation ρ σ (UniversalEnvelopingAlgebra.ι ℤ (1 : ℤ))
      inclusion) = (5 : M) := by
  change (HopfAlgebra.homRepresentation ρ σ
    (UniversalEnvelopingAlgebra.ι ℤ (1 : ℤ)) inclusion (1 : M)).down = (5 : M)
  rw [HopfAlgebra.homRepresentation_primitive ρ σ
    (UniversalEnvelopingAlgebra.isPrimitiveElem_ι ℤ ℤ (1 : ℤ))]
  simp only [ρ, σ, LieModule.universalEnvelopingAction_ι]
  change (⁅(1 : ℤ), inclusion (1 : M)⁆ - inclusion ⁅(1 : ℤ), (1 : M)⁆).down = (5 : M)
  change ((1 : ℤ) • (1 : M)) - ((2 : ℤ) • (1 : M)) = (5 : M)
  decide

private def doubleTarget : N →ₗ⁅ℤ,ℤ⁆ N where
  toLinearMap :=
    { toFun := fun n => n + n
      map_add' := fun m n => add_add_add_comm m n m n
      map_smul' := by
        intro r n
        simpa only [RingHom.id_apply] using (smul_add r n n).symm }
  map_lie' := by
    intro x n
    change ⁅x, n⁆ + ⁅x, n⁆ = ⁅x, n + n⁆
    exact (lie_add x n n).symm

example : value inclusion = (1 : M) := rfl

example : value (HopfAlgebra.homRepresentation ρ σ
    (UniversalEnvelopingAlgebra.ι ℤ (1 : ℤ)) inclusion) = (5 : M) := primitiveValue

example : value (HopfAlgebra.homRepresentation ρ σ
    (UniversalEnvelopingAlgebra.ι ℤ (1 : ℤ)) inclusion) ≠ (1 : M) := by
  rw [primitiveValue]
  decide

example : HopfAlgebra.homRepresentation ρ σ
    (UniversalEnvelopingAlgebra.ι ℤ (1 : ℤ)) inclusion ≠ 0 := by
  intro h
  have hv := congrArg value h
  rw [primitiveValue] at hv
  change (5 : M) = 0 at hv
  exact (by decide : (5 : M) ≠ 0) hv

example : value (LieModule.universalEnvelopingAction ℤ ℤ H
    (UniversalEnvelopingAlgebra.ι ℤ (1 : ℤ)) inclusion) = (5 : M) := by
  rw [← LieModule.homAction_eq ℤ ℤ]
  exact primitiveValue

example : value (LieModule.universalEnvelopingAction ℤ ℤ H
    (algebraMap ℤ U (2 : ℤ)) inclusion) = (2 : M) := by
  rw [LieModule.universalEnvelopingAction_algebraMap]
  change (2 : ℤ) • (1 : M) = (2 : M)
  decide

example :
    letI := LieModule.universalEnvelopingModule ℤ ℤ (H ⊗[ℤ] M)
    letI := LieModule.universalEnvelopingModule ℤ ℤ N
    LieModule.universalEnvelopingEval ℤ ℤ (inclusion ⊗ₜ[ℤ] (1 : M)) =
      ULift.up (1 : M) := by
  exact LieModule.universalEnvelopingEval_tmul ℤ ℤ inclusion (1 : M)

example :
    letI : Module ℤ H := LinearMap.module
    letI : Module ℤ (H ⊗[ℤ] M) := TensorProduct.instModule
    letI := LieModule.universalEnvelopingModule ℤ ℤ (H ⊗[ℤ] M)
    letI : SMul U (H ⊗[ℤ] M) :=
      (LieModule.universalEnvelopingModule ℤ ℤ (H ⊗[ℤ] M)).toDistribMulAction.toDistribSMul.toSMul
    letI := LieModule.universalEnvelopingModule ℤ ℤ N
    LieModule.universalEnvelopingEval ℤ ℤ
      ((UniversalEnvelopingAlgebra.ι ℤ (1 : ℤ)) • (inclusion ⊗ₜ[ℤ] (1 : M))) =
      ULift.up (1 : M) := by
  letI : Module ℤ H := LinearMap.module
  letI : Module ℤ (H ⊗[ℤ] M) := TensorProduct.instModule
  letI := LieModule.universalEnvelopingModule ℤ ℤ (H ⊗[ℤ] M)
  letI : SMul U (H ⊗[ℤ] M) :=
    (LieModule.universalEnvelopingModule ℤ ℤ (H ⊗[ℤ] M)).toDistribMulAction.toDistribSMul.toSMul
  letI := LieModule.universalEnvelopingModule ℤ ℤ N
  let ev : H ⊗[ℤ] M →ₗ[U] N :=
    LieModule.universalEnvelopingEval ℤ ℤ (M := M) (N := N)
  change ev ((UniversalEnvelopingAlgebra.ι ℤ (1 : ℤ)) • (inclusion ⊗ₜ[ℤ] (1 : M))) = _
  have he : ev (inclusion ⊗ₜ[ℤ] (1 : M)) = ULift.up (1 : M) :=
    LieModule.universalEnvelopingEval_tmul ℤ ℤ inclusion (1 : M)
  calc
    ev ((UniversalEnvelopingAlgebra.ι ℤ (1 : ℤ)) • (inclusion ⊗ₜ[ℤ] (1 : M))) =
        (UniversalEnvelopingAlgebra.ι ℤ (1 : ℤ)) • ev (inclusion ⊗ₜ[ℤ] (1 : M)) :=
      ev.map_smul _ _
    _ = (UniversalEnvelopingAlgebra.ι ℤ (1 : ℤ)) • (ULift.up (1 : M) : N) :=
      congrArg (fun n : N => (UniversalEnvelopingAlgebra.ι ℤ (1 : ℤ)) • n) he
    _ = ULift.up (1 : M) := by
      rw [LieModule.universalEnvelopingModule_smul_ι]
      change ULift.up ((1 : ℤ) • (1 : M)) = ULift.up (1 : M)
      decide

example :
    letI := LieModule.universalEnvelopingModule ℤ ℤ (H ⊗[ℤ] M)
    letI := LieModule.universalEnvelopingModule ℤ ℤ N
    letI := LieModule.universalEnvelopingModule ℤ ℤ H
    (LieModule.universalEnvelopingCurryEquiv ℤ ℤ
      (LieModule.universalEnvelopingEval ℤ ℤ : H ⊗[ℤ] M →ₗ[U] N)) inclusion (1 : M) =
      ULift.up (1 : M) := by
  rw [LieModule.universalEnvelopingCurryEquiv_apply,
    LieModule.universalEnvelopingEval_tmul]
  rfl

example :
    letI := LieModule.universalEnvelopingModule ℤ ℤ H
    LieModule.universalEnvelopingHomMap ℤ ℤ (LieModuleHom.id : M →ₗ⁅ℤ,ℤ⁆ M)
      doubleTarget inclusion (1 : M) = ULift.up (2 : M) := by
  change ULift.up ((1 : M) + (1 : M)) = ULift.up (2 : M)
  decide

end MathlibExtTest.UniversalEnvelopingHomAction
