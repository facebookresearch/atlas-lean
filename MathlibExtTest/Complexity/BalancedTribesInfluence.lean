/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BalancedTribesInfluence

open BooleanCube Finset
open scoped BigOperators

-- For a one-bit tribe, the circuit is a single literal and every flip changes its value.
example : (𝔼 x : (Fin 1 → BoolCube 1), if
    decide (∃ i, Function.update x 0 (flipCoord (x 0) 0) i = fun _ => true) ≠
      decide (∃ i, x i = fun _ => true) then (1:ℝ) else 0) = 1 := by
  simpa using (tribes_pivotality 0 0).2.1 0 0
