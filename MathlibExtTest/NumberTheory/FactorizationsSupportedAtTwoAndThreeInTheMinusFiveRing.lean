/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FactorizationsSupportedAtTwoAndThreeInTheMinusFiveRing

example :
    let O := QuadraticAlgebra ℤ (-5) 0
    let w : O := QuadraticAlgebra.omega
    let v : Fin 6 → O := ![2, 3, 1 + w, 1 - w, 2 - w, 2 + w]
    Nat.card {x : Fin 6 → ℕ // Associated (∏ i, v i ^ x i) ((2 : O) ^ 8 * 3 ^ 8)} = 85 := by
  exact ((MetaMathlibExt.factorizations_supported_at_two_and_three_in_the_minus_five_ring
    8 8).2.2.2.2.2.2 (by decide)).trans (by decide +kernel)
