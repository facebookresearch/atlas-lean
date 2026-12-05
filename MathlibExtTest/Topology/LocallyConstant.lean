/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.LocallyConstant
public import Mathlib.Topology.Instances.ZMod

import Mathlib.LinearAlgebra.StdBasis

/-- Smoke test: the constant function on `Multiplicative (ZMod 2)` is invariant
under a neighborhood of `1`. -/
example : ∃ W : Set (Multiplicative (ZMod 2)), IsOpen W ∧ (1 : Multiplicative (ZMod 2)) ∈ W ∧
    ∀ g : Multiplicative (ZMod 2), ∀ w ∈ W, (fun _ => (1 : ℤ)) (g * w) = (fun _ => (1 : ℤ)) g ∧
      (fun _ => (1 : ℤ)) (w * g) = (fun _ => (1 : ℤ)) g :=
  IsLocallyConstant.exists_isOpen_one_mem_forall_mul_eq_of_hasCompactSupport _
    (IsLocallyConstant.const _) (HasCompactSupport.of_compactSpace _)

open MathlibExt.Algebra.ContinuousIntegerFunctionsFreeKourovka2Problem36Wanted

example : continuousIntegerFunctionsFreeAbelian := continuousIntegerFunctionsFreeAbelian_holds

private def boolCoordinates : C(Bool, ℤ) ≃ₗ[ℤ] (Bool → ℤ) where
  __ := ContinuousMap.equivFnOfDiscrete
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

-- Independently exhibit a basis on the two-point discrete space.
private noncomputable def boolBasis : Module.Basis Bool ℤ C(Bool, ℤ) :=
  (Pi.basisFun ℤ Bool).map boolCoordinates.symm

example : Module.Free ℤ C(Bool, ℤ) := Module.Free.of_basis boolBasis

-- The basis vector for `false` has the coordinates (1, 0), checked pointwise.
example : (boolBasis false) false = 1 ∧ (boolBasis false) true = 0 := by
  change (Pi.basisFun ℤ Bool false) false = 1 ∧ (Pi.basisFun ℤ Bool false) true = 0
  simp [Pi.basisFun_apply]
