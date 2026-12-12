/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ActiveJuntaNoisyInfluence
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example (f : BoolCube 3 → ℝ) (h : ∀ x, f x = 1 ∨ f x = -1) :=
  active_junta_noisy_influence univ f h (by simpa using dependsOn_univ f)
    ⟨1/2, by norm_num, by norm_num⟩
