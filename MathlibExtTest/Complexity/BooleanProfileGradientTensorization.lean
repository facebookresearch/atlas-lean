/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BooleanProfileGradientTensorization
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example (n : ℕ) (f : BooleanCube.BoolCube n → ℝ) (h : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :=
  boolean_profile_gradient_tensorization (fun _ => 0) (by simp)
    (by intro a ha b hb; positivity) n f h
