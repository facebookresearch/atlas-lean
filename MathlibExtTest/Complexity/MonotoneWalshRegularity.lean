/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.MonotoneWalshRegularity
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example (f : BoolCube 3 → ℝ) (h : Monotone f) (sgn : ∀ x, f x = 1 ∨ f x = -1) :
    |boolFourierCoeff 3 f {0,1}| ≤ boolFourierCoeff 3 f {1} :=
  (monotone_walsh_regularity f h sgn).1 _ 1 (by simp)
