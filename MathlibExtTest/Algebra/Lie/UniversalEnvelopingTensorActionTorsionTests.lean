/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.Algebra.Lie.UniversalEnveloping.TensorModuleAction
public import Mathlib.Data.ZMod.Basic

/-!
# Nonfree tensor coefficients under enveloping actions

Each integer Lie action on ZMod 6 multiplies by 2. The coproduct gives diagonal value 4 on
the tensor of units, detected by actual multiplication of coefficients. This value is nonzero.
The generator 3 kills that coordinate, and the triple tensor has generator-1 coordinate 0,
while the ground scalar 2 has coordinate 2. Doubling a coefficient changes the pair coordinate
to 2. Associativity, tensor exchange, units and independent lift heights retain actual values.
-/

@[expose] public section
noncomputable section

open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace MathlibExtTest.UniversalEnvelopingTensorAction

private def twiceLie : ℤ →ₗ⁅ℤ⁆ ℤ where
  toLinearMap := (2 : ℤ) • LinearMap.id
  map_lie' := by
    intro x y
    simp only [LieRing.of_associative_ring_bracket, mul_comm, sub_self, map_zero]
    change (2 : ℤ) • (0 : ℤ) = 0
    exact smul_zero (2 : ℤ)

private abbrev V := ZMod 6
private abbrev U := UniversalEnvelopingAlgebra ℤ ℤ
private abbrev T := V ⊗[ℤ] V

private instance : LieRingModule ℤ V :=
  letI : LieRingModule ℤ V := LieRingModule.ofAssociativeModule
  LieRingModule.compLieHom V twiceLie
private instance : LieModule ℤ ℤ V := by
  letI : LieRingModule ℤ V := LieRingModule.ofAssociativeModule
  letI : LieModule ℤ ℤ V := LieModule.ofAssociativeModule
  exact LieModule.compLieHom V twiceLie

private def ρ := LieModule.universalEnvelopingAction ℤ ℤ V
private theorem ρ_ι (x : ℤ) (m : V) : ρ (UniversalEnvelopingAlgebra.ι ℤ x) m = ⁅x, m⁆ :=
  LieModule.universalEnvelopingAction_ι ℤ ℤ V x m
private def detector : T →ₗ[ℤ] V := (Algebra.TensorProduct.lmul' (S := V) ℤ).toLinearMap
private theorem detector_tmul (m n : V) : detector (m ⊗ₜ[ℤ] n) = m * n :=
  Algebra.TensorProduct.lmul'_apply_tmul m n
private def detectorThree : T ⊗[ℤ] V →ₗ[ℤ] V := detector.comp (detector.rTensor V)
private theorem detectorThree_tmul (m n p : V) :
    detectorThree ((m ⊗ₜ[ℤ] n) ⊗ₜ[ℤ] p) = (m * n) * p := by
  change detector (detector (m ⊗ₜ[ℤ] n) ⊗ₜ[ℤ] p) = (m * n) * p
  rw [detector_tmul, detector_tmul]

private theorem pairValue :
    detector (Bialgebra.tensorRepresentation ρ ρ (UniversalEnvelopingAlgebra.ι ℤ (1 : ℤ))
      ((1 : V) ⊗ₜ[ℤ] (1 : V))) = (4 : V) := by
  rw [Bialgebra.tensorRepresentation_primitive ρ ρ
    (UniversalEnvelopingAlgebra.isPrimitiveElem_ι ℤ ℤ (1 : ℤ)), map_add]
  simp only [ρ_ι]
  change detector (⁅(1 : ℤ), (1 : V)⁆ ⊗ₜ[ℤ] (1 : V)) +
    detector ((1 : V) ⊗ₜ[ℤ] ⁅(1 : ℤ), (1 : V)⁆) = (4 : V)
  rw [detector_tmul, detector_tmul]
  change ((2 : ℤ) • (1 : V)) * (1 : V) + (1 : V) * ((2 : ℤ) • (1 : V)) = (4 : V)
  decide

private def double : V →ₗ⁅ℤ,ℤ⁆ V where
  toLinearMap :=
    { toFun := fun m => m + m
      map_add' := fun m n => add_add_add_comm m n m n
      map_smul' := by
        intro r m
        simpa only [RingHom.id_apply] using (smul_add r m m).symm }
  map_lie' := by
    intro x m
    change ⁅x, m⁆ + ⁅x, m⁆ = ⁅x, m + m⁆
    exact (lie_add x m m).symm

example : detector ((1 : V) ⊗ₜ[ℤ] (1 : V)) = (1 : V) := by
  rw [detector_tmul]
  decide

example : detector (Bialgebra.tensorRepresentation ρ ρ
    (UniversalEnvelopingAlgebra.ι ℤ (1 : ℤ)) ((1 : V) ⊗ₜ[ℤ] (1 : V))) = (4 : V) := pairValue

example : Bialgebra.tensorRepresentation ρ ρ (UniversalEnvelopingAlgebra.ι ℤ (1 : ℤ))
    ((1 : V) ⊗ₜ[ℤ] (1 : V)) ≠ 0 := by
  intro h
  have hd := congrArg detector h
  rw [pairValue, map_zero] at hd
  exact (by decide : (4 : V) ≠ 0) hd

example : detector (Bialgebra.tensorRepresentation ρ ρ
    (UniversalEnvelopingAlgebra.ι ℤ (3 : ℤ)) ((1 : V) ⊗ₜ[ℤ] (1 : V))) = 0 := by
  rw [Bialgebra.tensorRepresentation_primitive ρ ρ
    (UniversalEnvelopingAlgebra.isPrimitiveElem_ι ℤ ℤ (3 : ℤ)), map_add]
  simp only [ρ_ι]
  change detector (⁅(3 : ℤ), (1 : V)⁆ ⊗ₜ[ℤ] (1 : V)) +
    detector ((1 : V) ⊗ₜ[ℤ] ⁅(3 : ℤ), (1 : V)⁆) = 0
  rw [detector_tmul, detector_tmul]
  change ((6 : ℤ) • (1 : V)) * (1 : V) + (1 : V) * ((6 : ℤ) • (1 : V)) = 0
  decide

example : detector (LieModule.universalEnvelopingAction ℤ ℤ T
    (UniversalEnvelopingAlgebra.ι ℤ (1 : ℤ)) ((1 : V) ⊗ₜ[ℤ] (1 : V))) = (4 : V) := by
  rw [LieModule.universalEnvelopingAction_ι]
  simp only [TensorProduct.LieModule.lie_tmul_right, map_add, detector_tmul]
  change ((2 : ℤ) • (1 : V)) * (1 : V) + (1 : V) * ((2 : ℤ) • (1 : V)) = (4 : V)
  decide

example : TensorProduct.map double.toLinearMap (LinearMap.id : V →ₗ[ℤ] V)
      (Bialgebra.tensorRepresentation ρ ρ (UniversalEnvelopingAlgebra.ι ℤ (1 : ℤ))
        ((1 : V) ⊗ₜ[ℤ] (1 : V))) =
    Bialgebra.tensorRepresentation ρ ρ (UniversalEnvelopingAlgebra.ι ℤ (1 : ℤ))
      (TensorProduct.map double.toLinearMap (LinearMap.id : V →ₗ[ℤ] V)
        ((1 : V) ⊗ₜ[ℤ] (1 : V))) := by
  exact LieModule.tensorAction_naturality ℤ ℤ double LieModuleHom.id
    (UniversalEnvelopingAlgebra.ι ℤ (1 : ℤ)) ((1 : V) ⊗ₜ[ℤ] (1 : V))

example : detector (TensorProduct.map double.toLinearMap (LinearMap.id : V →ₗ[ℤ] V)
    (Bialgebra.tensorRepresentation ρ ρ (UniversalEnvelopingAlgebra.ι ℤ (1 : ℤ))
      ((1 : V) ⊗ₜ[ℤ] (1 : V)))) = (2 : V) := by
  rw [Bialgebra.tensorRepresentation_primitive ρ ρ
    (UniversalEnvelopingAlgebra.isPrimitiveElem_ι ℤ ℤ (1 : ℤ))]
  simp only [ρ_ι]
  change detector (TensorProduct.map double.toLinearMap (LinearMap.id : V →ₗ[ℤ] V)
    (⁅(1 : ℤ), (1 : V)⁆ ⊗ₜ[ℤ] (1 : V) + (1 : V) ⊗ₜ[ℤ] ⁅(1 : ℤ), (1 : V)⁆)) = (2 : V)
  rw [map_add, TensorProduct.map_tmul, TensorProduct.map_tmul,
    map_add, detector_tmul, detector_tmul]
  change ((2 : V) + (2 : V)) * (1 : V) + ((1 : V) + (1 : V)) * (2 : V) = (2 : V)
  decide

example : detectorThree (LieModule.universalEnvelopingAction ℤ ℤ (T ⊗[ℤ] V)
    (UniversalEnvelopingAlgebra.ι ℤ (1 : ℤ))
      (((1 : V) ⊗ₜ[ℤ] (1 : V)) ⊗ₜ[ℤ] (1 : V))) = 0 := by
  rw [LieModule.universalEnvelopingAction_ι]
  simp only [TensorProduct.LieModule.lie_tmul_right, TensorProduct.add_tmul,
    TensorProduct.tmul_add, map_add, detectorThree_tmul]
  change ((((2 : ℤ) • (1 : V)) * (1 : V)) * (1 : V) +
    ((1 : V) * ((2 : ℤ) • (1 : V))) * (1 : V)) +
      ((1 : V) * (1 : V)) * ((2 : ℤ) • (1 : V)) = 0
  decide

example : detectorThree (LieModule.universalEnvelopingAction ℤ ℤ (T ⊗[ℤ] V)
    (algebraMap ℤ U (2 : ℤ)) (((1 : V) ⊗ₜ[ℤ] (1 : V)) ⊗ₜ[ℤ] (1 : V))) = (2 : V) := by
  rw [LieModule.universalEnvelopingAction_algebraMap, map_smul, detectorThree_tmul]
  decide

example :
    letI := LieModule.universalEnvelopingModule ℤ ℤ (ULift.{3} T)
    letI := LieModule.universalEnvelopingModule ℤ ℤ (ULift.{1} V ⊗[ℤ] ULift.{2} V)
    (LieModule.universalEnvelopingTensorLiftEquiv ℤ ℤ :
      ULift.{3} T ≃ₗ[U] ULift.{1} V ⊗[ℤ] ULift.{2} V)
        (ULift.up ((1 : V) ⊗ₜ[ℤ] (1 : V))) =
      (ULift.up (1 : V) : ULift.{1} V) ⊗ₜ[ℤ] (ULift.up (1 : V) : ULift.{2} V) := by
  exact LieModule.universalEnvelopingTensorLiftEquiv_up_tmul.{0, 0, 0, 0, 3, 1, 2}
    ℤ ℤ (1 : V) (1 : V)

example :
    letI := LieModule.universalEnvelopingModule ℤ ℤ (T ⊗[ℤ] V)
    letI := LieModule.universalEnvelopingModule ℤ ℤ (V ⊗[ℤ] T)
    LieModule.universalEnvelopingTensorAssoc ℤ ℤ
      (((1 : V) ⊗ₜ[ℤ] (2 : V)) ⊗ₜ[ℤ] (3 : V)) =
      (1 : V) ⊗ₜ[ℤ] ((2 : V) ⊗ₜ[ℤ] (3 : V)) :=
  LieModule.universalEnvelopingTensorAssoc_tmul ℤ ℤ (1 : V) (2 : V) (3 : V)

example :
    letI := LieModule.universalEnvelopingModule ℤ ℤ T
    LieModule.universalEnvelopingTensorComm ℤ ℤ ((1 : V) ⊗ₜ[ℤ] (2 : V)) =
      (2 : V) ⊗ₜ[ℤ] (1 : V) := rfl

example :
    letI := LieModule.universalEnvelopingModule ℤ ℤ
      (TrivialLieModule ℤ ℤ ℤ ⊗[ℤ] V)
    letI := LieModule.universalEnvelopingModule ℤ ℤ V
    LieModule.universalEnvelopingTensorLeftUnit ℤ ℤ
      (((TrivialLieModule.equiv ℤ ℤ ℤ).symm (2 : ℤ)) ⊗ₜ[ℤ] (1 : V)) = (2 : V) := by
  change (2 : ℤ) • (1 : V) = (2 : V)
  decide

end MathlibExtTest.UniversalEnvelopingTensorAction
