/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.OddBLRAcceptance

open BooleanCube Finset
open scoped BigOperators

-- A constant function has no odd Fourier coefficients, and is accepted exactly half the time.
example (n : ℕ) : (𝔼 b : Bool, 𝔼 _x : BoolCube n, 𝔼 _y : BoolCube n,
    if (1 : ℝ) = cubeVal b then (1 : ℝ) else 0) = 1 / 2 := by
  have h := odd_blr_acceptance (n := n) (fun _ => 1) (fun _ => Or.inl rfl)
  simpa [boolFourierCoeff_const, sum_filter] using h
