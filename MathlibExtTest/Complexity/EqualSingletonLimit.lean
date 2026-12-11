/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.EqualSingletonLimit
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example (f : BoolCube 6 → ℝ) (h : ∀ x, |f x| = 1)
    (e : ∀ i j, boolFourierCoeff 6 f {i} = boolFourierCoeff 6 f {j}) :=
  equal_singleton_limit.2 6 (by decide) f h e
