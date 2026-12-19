/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BoundedNoisyMoment
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example (f : BoolCube 2 → ℝ) (h : ∀ x, |f x| ≤ 1) :=
  bounded_noisy_moment f h (e := 1/2) (q := 3) ⟨by norm_num, by norm_num⟩ (by norm_num)
