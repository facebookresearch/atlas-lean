/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CubeNeighborhoodTomography
import Mathlib.Tactic

open BooleanCube Finset
open scoped BigOperators

example (n : ℕ) (hn : 2 ≤ n) (even : Even n) (f g : BoolCube n → ℝ)
    (h : ∀ x, f x + ∑ i, f (flipCoord x i) = g x + ∑ i, g (flipCoord x i)) : f = g :=
  (cube_neighborhood_tomography n hn).2.2.2.1 even (funext h)
