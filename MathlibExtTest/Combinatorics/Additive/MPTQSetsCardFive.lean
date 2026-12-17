/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.MPTQSetsCardFive
import Mathlib.Tactic.NormNum

open scoped Pointwise
open MetaMathlibExt

-- The empty set satisfies the positivity hypothesis vacuously.
example : ¬ IsMPTQSet (∅ : Finset ℝ) := by
  rw [isMPTQSet_iff_card_log_sub_lt_card_log_add (by simp : ∀ x ∈ (∅ : Finset ℝ), 0 < x)]
  simp

-- The logarithms of these five positive numbers are not centrally symmetric and have
-- just five distinct positive differences (in units of `log 2`).
example : (({1, 2, 4, 8, 32} : Finset ℝ) * {1, 2, 4, 8, 32}).card ≤
    (({1, 2, 4, 8, 32} : Finset ℝ) / {1, 2, 4, 8, 32}).card := by
  let A : Finset ℝ := {1, 2, 4, 8, 32}
  have hA : A.card = 5 := by
    norm_num [A, Finset.card_insert_of_notMem, Finset.mem_insert, Finset.mem_singleton]
  have hzero : (0 : ℝ) ∉ A := by norm_num [A, Finset.mem_insert, Finset.mem_singleton]
  exact le_of_not_gt fun h ↦ not_isMPTQSet_of_card_eq_five hA ⟨hzero, h⟩

-- Three negative members require the sign reduction to the two-negative case.
example : ¬ IsMPTQSet ({-1, -2, -4, 8, 16} : Finset ℝ) := by
  apply not_isMPTQSet_of_card_eq_five
  norm_num [Finset.card_insert_of_notMem, Finset.mem_insert, Finset.mem_singleton]
