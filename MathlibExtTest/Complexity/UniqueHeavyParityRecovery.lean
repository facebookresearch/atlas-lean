/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.UniqueHeavyParityRecovery

open BooleanCube Finset
open scoped BigOperators

example {n m : ℕ} (hm : 0 < m) (f : BoolCube n → ℝ) (h : ∀ x, f x = 1 ∨ f x = -1)
    (S : Finset (Fin n)) {γ : ℝ} (pos : 0 < γ) (large : 1/2 + γ ≤ |boolFourierCoeff n f S|) :
    univ.filter (fun i => (𝔼 x, f x * f (flipCoord x i)) < 0) = S :=
  (unique_heavy_parity_recovery hm f h S pos large).1
