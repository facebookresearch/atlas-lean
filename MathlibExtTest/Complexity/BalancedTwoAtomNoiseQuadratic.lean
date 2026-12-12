/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BalancedTwoAtomNoiseQuadratic
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example (r : ℝ) : let Q := fun y : ℝ => ((1/5)*(1+y)+(2/5)*(1-y))^2+
      r*(1/5)*(4/5)*((1+y)-(1-y)/2)^2
    (∀ y,Q y=Q (-y)) ↔ r=1 := by
  have h := (balanced_two_atom_noise_quadratic 1 2 (1/5) (2/5) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1 r
  norm_num at h ⊢; exact h
