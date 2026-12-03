/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

import MathlibExt.LinearAlgebra.TensorProduct.CompatibleSMulNaturality
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Module.ULift
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Residue tensors across integer and lifted scalar presentations

The comparisons preserve the actual pure tensor 3 ⊗ 4 over ZMod 5. Multiplication
through the stock left unitor gives residue 2, which distinguishes this model
from the modulus-zero integer case with value 12. Multiplication of the two
factors by 2 and 3 tests both naturality comparisons. The lifted example uses
ULift into Type 1 with its canonical module structures.
-/

noncomputable section

open scoped TensorProduct

namespace ResidueUniverseComparisonSmoke

universe u v w

private instance compatibleIntegerResidue (n : ℕ) (M : Type u) (N : Type v)
    [AddCommGroup M] [AddCommGroup N] [Module (ZMod n) M] [Module (ZMod n) N] :
    TensorProduct.CompatibleSMul ℤ (ZMod n) M N :=
  TensorProduct.CompatibleSMul.of_algebraMap_surjective M N ZMod.intCast_surjective

private instance compatibleIntegerLiftedResidue (n : ℕ) (M : Type u) (N : Type v)
    [AddCommGroup M] [AddCommGroup N]
    [Module (ULift.{w} (ZMod n)) M] [Module (ULift.{w} (ZMod n)) N] :
    TensorProduct.CompatibleSMul ℤ (ULift.{w} (ZMod n)) M N := by
  apply TensorProduct.CompatibleSMul.of_algebraMap_surjective
  intro a
  obtain ⟨z, hz⟩ := ZMod.intCast_surjective a.down
  refine ⟨z, ?_⟩
  apply ULift.ext
  exact hz

private abbrev Residue := ZMod 5
private abbrev LiftedResidue := ULift.{1} (ZMod 5)

private def twice : Residue →ₗ[Residue] Residue :=
  (LinearMap.lsmul Residue Residue) 2

private def thrice : Residue →ₗ[Residue] Residue :=
  (LinearMap.lsmul Residue Residue) 3

private def residueForward : Residue ⊗[ℤ] Residue ≃ₗ[ℤ] Residue ⊗[Residue] Residue :=
  (TensorProduct.equivOfCompatibleSMul ℤ Residue ℤ Residue Residue).symm

private def liftedBackward :
    LiftedResidue ⊗[LiftedResidue] LiftedResidue ≃ₗ[ℤ]
      LiftedResidue ⊗[ℤ] LiftedResidue :=
  TensorProduct.equivOfCompatibleSMul ℤ LiftedResidue ℤ LiftedResidue LiftedResidue

-- Both canonical linear maps preserve the original pure value in their own direction.
example :
    TensorProduct.mapOfCompatibleSMul Residue ℤ ℤ Residue Residue
        ((3 : Residue) ⊗ₜ[ℤ] (4 : Residue)) =
      (3 : Residue) ⊗ₜ[Residue] (4 : Residue) ∧
    TensorProduct.mapOfCompatibleSMul ℤ Residue Residue Residue Residue
        ((3 : Residue) ⊗ₜ[Residue] (4 : Residue)) =
      (3 : Residue) ⊗ₜ[ℤ] (4 : Residue) := by
  constructor <;> rfl

-- The canonical equivalence evaluates to the nontrivial residue 12 = 2 mod 5.
example :
    TensorProduct.lid Residue Residue
        (residueForward ((3 : Residue) ⊗ₜ[ℤ] (4 : Residue))) = 2 := by
  change TensorProduct.lid Residue Residue
    ((3 : Residue) ⊗ₜ[Residue] (4 : Residue)) = 2
  rw [TensorProduct.lid_tmul]
  change (3 : ZMod 5) * 4 = 2
  decide

-- The inverse comparison preserves the actual tensor, not only its multiplied image.
example :
    residueForward.symm ((4 : Residue) ⊗ₜ[Residue] (3 : Residue)) =
      (4 : Residue) ⊗ₜ[ℤ] (3 : Residue) := by
  rfl

-- Nonidentity maps on both factors commute with the canonical residue comparison.
example :
    TensorProduct.map twice thrice
        (residueForward ((3 : Residue) ⊗ₜ[ℤ] (4 : Residue))) =
      residueForward
        (TensorProduct.map twice.toAddMonoidHom.toIntLinearMap
          thrice.toAddMonoidHom.toIntLinearMap
          ((3 : Residue) ⊗ₜ[ℤ] (4 : Residue))) := by
  let e := TensorProduct.equivOfCompatibleSMul ℤ Residue ℤ Residue Residue
  apply e.injective
  have hn := LinearMap.congr_fun
    (TensorProduct.equivOfCompatibleSMul_naturality ℤ Residue twice thrice)
    (residueForward ((3 : Residue) ⊗ₜ[ℤ] (4 : Residue)))
  change TensorProduct.map (twice.restrictScalars ℤ) (thrice.restrictScalars ℤ)
      (e (e.symm ((3 : Residue) ⊗ₜ[ℤ] (4 : Residue)))) =
    e (TensorProduct.map twice thrice
      (e.symm ((3 : Residue) ⊗ₜ[ℤ] (4 : Residue)))) at hn
  rw [e.apply_symm_apply] at hn
  change e (TensorProduct.map twice thrice
      (e.symm ((3 : Residue) ⊗ₜ[ℤ] (4 : Residue)))) =
    e (e.symm (TensorProduct.map (twice.restrictScalars ℤ) (thrice.restrictScalars ℤ)
      ((3 : Residue) ⊗ₜ[ℤ] (4 : Residue))))
  rw [e.apply_symm_apply]
  exact hn.symm

-- These factor maps have a concrete value after tensor multiplication: 6 * 12 = 2 mod 5.
example :
    TensorProduct.lid Residue Residue
        (TensorProduct.map twice thrice
          ((3 : Residue) ⊗ₜ[Residue] (4 : Residue))) = 2 := by
  rw [TensorProduct.map_tmul, TensorProduct.lid_tmul]
  change ((2 : ZMod 5) * 3) * (3 * 4) = 2
  decide

-- The universe-lifted comparison has the opposite direction and the same pure coordinates.
example :
    liftedBackward ((3 : LiftedResidue) ⊗ₜ[LiftedResidue] (4 : LiftedResidue)) =
      (3 : LiftedResidue) ⊗ₜ[ℤ] (4 : LiftedResidue) ∧
    liftedBackward.symm ((4 : LiftedResidue) ⊗ₜ[ℤ] (3 : LiftedResidue)) =
      (4 : LiftedResidue) ⊗ₜ[LiftedResidue] (3 : LiftedResidue) := by
  constructor <;> rfl

-- Evaluate the inverse lifted comparison through the real lifted coefficient action.
example :
    (TensorProduct.lid LiftedResidue LiftedResidue
      (liftedBackward.symm ((3 : LiftedResidue) ⊗ₜ[ℤ] (4 : LiftedResidue)))).down = 2 := by
  change (TensorProduct.lid LiftedResidue LiftedResidue
    ((3 : LiftedResidue) ⊗ₜ[LiftedResidue] (4 : LiftedResidue))).down = 2
  rw [TensorProduct.lid_tmul]
  change (3 : ZMod 5) * 4 = 2
  decide

-- Naturality is also tested on the actual Type-1 lifted pure tensor with two nonidentity maps.
example :
    let f : LiftedResidue →ₗ[LiftedResidue] LiftedResidue :=
      (LinearMap.lsmul LiftedResidue LiftedResidue) 2
    let g : LiftedResidue →ₗ[LiftedResidue] LiftedResidue :=
      (LinearMap.lsmul LiftedResidue LiftedResidue) 3
    TensorProduct.map (f.restrictScalars ℤ) (g.restrictScalars ℤ)
        (liftedBackward ((3 : LiftedResidue) ⊗ₜ[LiftedResidue] (4 : LiftedResidue))) =
      liftedBackward
        (TensorProduct.map f g
          ((3 : LiftedResidue) ⊗ₜ[LiftedResidue] (4 : LiftedResidue))) := by
  dsimp only
  exact LinearMap.congr_fun
    (TensorProduct.equivOfCompatibleSMul_naturality ℤ LiftedResidue
      ((LinearMap.lsmul LiftedResidue LiftedResidue) 2)
      ((LinearMap.lsmul LiftedResidue LiftedResidue) 3))
    ((3 : LiftedResidue) ⊗ₜ[LiftedResidue] (4 : LiftedResidue))

-- Modulus zero is the integer case, with no residue collapse from 12 to 2.
example :
    TensorProduct.lid (ZMod 0) (ZMod 0)
      ((TensorProduct.equivOfCompatibleSMul ℤ (ZMod 0) ℤ (ZMod 0) (ZMod 0)).symm
        ((3 : ZMod 0) ⊗ₜ[ℤ] (4 : ZMod 0))) = 12 := by
  change TensorProduct.lid (ZMod 0) (ZMod 0)
    ((3 : ZMod 0) ⊗ₜ[ZMod 0] (4 : ZMod 0)) = 12
  rw [TensorProduct.lid_tmul]
  change (3 : ℤ) * 4 = 12
  norm_num

end ResidueUniverseComparisonSmoke
