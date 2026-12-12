/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SelectorTreePivotality
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example : (𝔼 x : SelectorInput 3, if selectorValue 3 (selectorToggle 3 [false,true] x) ≠
    selectorValue 3 x then (1:ℝ) else 0) = 1/8 := by
  have h := selector_tree_pivotality 3 [false,true] (by decide)
  norm_num at h ⊢; exact h
