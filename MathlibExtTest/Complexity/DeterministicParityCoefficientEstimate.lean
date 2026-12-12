/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.DeterministicParityCoefficientEstimate

open BooleanCube Finset
open scoped BigOperators

-- At dimension one every coefficient is recovered exactly (the exponent polynomial is constant).
example {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F] {s : ℕ}
    (enc : F ≃ₗ[ZMod 2] (Fin s → ZMod 2)) (f : BoolCube 1 → ℝ) (U : Finset (Fin 1)) :
    let x := fun (u : F × F) (i : Fin 1) => decide (dotProduct (enc (u.1^i.val)) (enc u.2) ≠ 1)
    (𝔼 u : F × F, f (x u) * cubeChi 1 U (x u)) = boolFourierCoeff 1 f U := by
  intro x; apply sub_eq_zero.mp
  simpa [x] using (deterministic_parity_coefficient_estimate enc f U).2
