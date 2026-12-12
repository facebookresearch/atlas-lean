/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.OddNoiseTestReduction
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example (f : BoolCube 2 → ℝ) (hg : ∀ x, |f x| ≤ 1) :=
  (odd_noise_test_reduction f hg (1/3) (by constructor <;> norm_num)).2.2.2.1
