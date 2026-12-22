/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SubstringDensityDisintegration
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {m n : ℕ} (d : BoolCube m → BoolCube n → ℝ) (nn : ∀ x y,0 ≤ d x y)
    (mass : (𝔼 x,𝔼 y,d x y)=1) (a : BoolCube m) (b : BoolCube n) (pos : 0<d a b) :
    0 < 𝔼 y,d a y := by
  have h := substring_density_disintegration d nn mass
  exact lt_of_le_of_ne (h.1 a) (fun e => pos.ne' ((h.2.2.1 a).mp e.symm b))
