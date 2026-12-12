/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CenteredCubePoissonInverse
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (f : BoolCube n → ℝ) (mean : (𝔼 x, f x) ≠ 0) :
    ¬ ∃ g : BoolCube n → ℝ, (fun x => ∑ i, (g x - g (flipCoord x i))/2) = f :=
  fun sol => mean ((centered_cube_poisson_inverse f).2.2.1.mp sol)
