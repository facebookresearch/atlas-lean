/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Dual.SeparatingFamily

-- The coordinate functions of `ℚ²` separate points, so two of them, in increasing order, give
-- coordinates on `ℚ²`.
example : ∃ n : Fin (Module.finrank ℚ (Fin 2 → ℚ)) → Fin 2, StrictMono n ∧
    Function.Bijective fun (v : Fin 2 → ℚ) j => (LinearMap.proj (n j) : (Fin 2 → ℚ) →ₗ[ℚ] ℚ) v :=
  Module.Dual.exists_strictMono_bijective_of_forall_apply_eq_zero _ fun _ hv =>
    funext fun i => hv i
