/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BalancedConjunctionWidths
import Mathlib.Tactic.NormNum

open MathlibExt.Combinatorics Finset
open scoped BigOperators

example {I : Type*} [Fintype I] (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (k : I → ℕ)
    (hk : ∀ i, 0 < k i) (budget : (∑ i, k i) = Fintype.card I * 2)
    (j : I) (hj : k j ≠ 2) : (∏ i, (1 - p^(k i))) < (1-p^2)^(Fintype.card I) := by
  have h := balanced_conjunction_widths p hp k 2 (by decide) hk budget
  exact lt_of_le_of_ne h.1 (fun eq => hj (h.2.1.mp eq j))
