/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.PartialCorrelationTurn
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (u : ℝ) (hu : u∈Set.Icc (65/256:ℝ) 1) :
    let R := fun k : ℝ => ((3/5)*k-(1/4)*(1/2))^2/((k-(1/4)^2)*(k-(1/2)^2))
    R (13/40)≤R u ∧ (R u=R (13/40) ↔ u=13/40) := by
  intro R
  have h := partial_correlation_turn (3/5) (1/4) (1/2) (by constructor <;> norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have z := h.2.2.2 u (by norm_num at *; exact hu)
  norm_num [R] at z ⊢; exact z
