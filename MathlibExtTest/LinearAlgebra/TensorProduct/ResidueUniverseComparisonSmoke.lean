/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

import MathlibExt.LinearAlgebra.TensorProduct.ZModRestrictNaturality
import MathlibExt.LinearAlgebra.TensorProduct.LiftedZModInteger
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

private abbrev Residue := ZMod 5
private abbrev LiftedResidue := ULift.{1} (ZMod 5)

private def twice : Residue →ₗ[Residue] Residue :=
  (LinearMap.lsmul Residue Residue) 2

private def thrice : Residue →ₗ[Residue] Residue :=
  (LinearMap.lsmul Residue Residue) 3

-- Both public linear maps preserve the original pure value in their own direction.
example :
    TensorProduct.intToZMod 5 Residue Residue
        ((3 : Residue) ⊗ₜ[ℤ] (4 : Residue)) =
      (3 : Residue) ⊗ₜ[Residue] (4 : Residue) ∧
    TensorProduct.zmodToInt 5 Residue Residue
        ((3 : Residue) ⊗ₜ[Residue] (4 : Residue)) =
      (3 : Residue) ⊗ₜ[ℤ] (4 : Residue) := by
  constructor
  · exact TensorProduct.intToZMod_tmul 5 Residue Residue 3 4
  · exact TensorProduct.zmodToInt_tmul 5 Residue Residue 3 4

-- The public equivalence evaluates to the nontrivial residue 12 = 2 mod 5.
example :
    TensorProduct.lid Residue Residue
        (TensorProduct.zmodRestrictIntEquiv 5 Residue Residue
          ((3 : Residue) ⊗ₜ[ℤ] (4 : Residue))) = 2 := by
  rw [TensorProduct.zmodRestrictIntEquiv_apply_tmul, TensorProduct.lid_tmul]
  change (3 : ZMod 5) * 4 = 2
  decide

-- The inverse comparison preserves the actual tensor, not only its multiplied image.
example :
    (TensorProduct.zmodRestrictIntEquiv 5 Residue Residue).symm
        ((4 : Residue) ⊗ₜ[Residue] (3 : Residue)) =
      (4 : Residue) ⊗ₜ[ℤ] (3 : Residue) := by
  exact TensorProduct.zmodRestrictIntEquiv_symm_apply_tmul 5 Residue Residue 4 3

-- Nonidentity maps on both factors commute with the public residue comparison.
example :
    TensorProduct.map twice thrice
        (TensorProduct.zmodRestrictIntEquiv 5 Residue Residue
          ((3 : Residue) ⊗ₜ[ℤ] (4 : Residue))) =
      TensorProduct.zmodRestrictIntEquiv 5 Residue Residue
        (TensorProduct.map twice.toAddMonoidHom.toIntLinearMap
          thrice.toAddMonoidHom.toIntLinearMap
          ((3 : Residue) ⊗ₜ[ℤ] (4 : Residue))) := by
  exact LinearMap.congr_fun
    (TensorProduct.zmodRestrictIntEquiv_naturality 5 twice thrice)
    ((3 : Residue) ⊗ₜ[ℤ] (4 : Residue))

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
    ScalarRestriction.liftedZModIntegerTensorEquiv 5 LiftedResidue LiftedResidue
        ((3 : LiftedResidue) ⊗ₜ[LiftedResidue] (4 : LiftedResidue)) =
      (3 : LiftedResidue) ⊗ₜ[ℤ] (4 : LiftedResidue) ∧
    (ScalarRestriction.liftedZModIntegerTensorEquiv 5 LiftedResidue LiftedResidue).symm
        ((4 : LiftedResidue) ⊗ₜ[ℤ] (3 : LiftedResidue)) =
      (4 : LiftedResidue) ⊗ₜ[LiftedResidue] (3 : LiftedResidue) := by
  constructor
  · exact ScalarRestriction.liftedZModIntegerTensorEquiv_tmul 5
      LiftedResidue LiftedResidue 3 4
  · exact ScalarRestriction.liftedZModIntegerTensorEquiv_symm_tmul 5
      LiftedResidue LiftedResidue 4 3

-- Evaluate the inverse lifted comparison through the real lifted coefficient action.
example :
    (TensorProduct.lid LiftedResidue LiftedResidue
      ((ScalarRestriction.liftedZModIntegerTensorEquiv 5 LiftedResidue LiftedResidue).symm
        ((3 : LiftedResidue) ⊗ₜ[ℤ] (4 : LiftedResidue)))).down = 2 := by
  rw [ScalarRestriction.liftedZModIntegerTensorEquiv_symm_tmul,
    TensorProduct.lid_tmul]
  change (3 : ZMod 5) * 4 = 2
  decide

-- Naturality is also tested on the actual Type-1 lifted pure tensor with two nonidentity maps.
example :
    let f : LiftedResidue →ₗ[LiftedResidue] LiftedResidue :=
      (LinearMap.lsmul LiftedResidue LiftedResidue) 2
    let g : LiftedResidue →ₗ[LiftedResidue] LiftedResidue :=
      (LinearMap.lsmul LiftedResidue LiftedResidue) 3
    TensorProduct.map (f.restrictScalars ℤ) (g.restrictScalars ℤ)
        (ScalarRestriction.liftedZModIntegerTensorEquiv 5 LiftedResidue LiftedResidue
          ((3 : LiftedResidue) ⊗ₜ[LiftedResidue] (4 : LiftedResidue))) =
      ScalarRestriction.liftedZModIntegerTensorEquiv 5 LiftedResidue LiftedResidue
        (TensorProduct.map f g
          ((3 : LiftedResidue) ⊗ₜ[LiftedResidue] (4 : LiftedResidue))) := by
  dsimp only
  exact LinearMap.congr_fun
    (ScalarRestriction.liftedZModIntegerTensorEquiv_naturality 5
      ((LinearMap.lsmul LiftedResidue LiftedResidue) 2)
      ((LinearMap.lsmul LiftedResidue LiftedResidue) 3))
    ((3 : LiftedResidue) ⊗ₜ[LiftedResidue] (4 : LiftedResidue))

-- Modulus zero is the integer case, with no residue collapse from 12 to 2.
example :
    TensorProduct.lid (ZMod 0) (ZMod 0)
      (TensorProduct.zmodRestrictIntEquiv 0 (ZMod 0) (ZMod 0)
        ((3 : ZMod 0) ⊗ₜ[ℤ] (4 : ZMod 0))) = 12 := by
  rw [TensorProduct.zmodRestrictIntEquiv_apply_tmul, TensorProduct.lid_tmul]
  change (3 : ℤ) * 4 = 12
  norm_num

end ResidueUniverseComparisonSmoke
