/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.MergerPivotInteraction
import Mathlib.Tactic

open MathlibExt.GameTheory.MergerPivotInteraction

example : ∃ r a b : Bool → ℝ, (∀ i, 0 ≤ r i ∧ a i ∈ Set.Icc 0 2 ∧ b i ∈ Set.Icc 0 2) ∧
    best (r + a) + best (r + b) - best r - best (r + a + b) = -2 := extremes 2 (by norm_num) false
