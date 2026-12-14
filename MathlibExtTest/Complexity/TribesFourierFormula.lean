/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TribesFourierFormula

open BooleanCube Finset
open scoped BigOperators

-- The all-empty frequency recovers the mean of the tribes function.
example (s w : ℕ) : (𝔼 x : Fin s → BoolCube w,
    if ∃ j, x j = (fun _ => false) then (-1 : ℝ) else 1) =
    2 * (1 - 1 / 2^w)^s - 1 := by
  simpa using tribes_fourier_coefficient s w (fun _ => ∅)
