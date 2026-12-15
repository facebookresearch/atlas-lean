/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksBinomial
import Mathlib.Tactic.NormNum

/-! # Boundary and saturation probes for the binomial enumeration -/

open Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacks
open WantedExt.Biology.ComputationalBiology.SaturatedRegularSimpleStacksWanted

-- The original theorem, including all `k` (not just those below the maximum).
example (n k : ℕ) (hn : 1 ≤ n) : (saturatedCount 2 n k : ℚ) = saturatedFormulaTwo n k :=
  saturatedCount_two_eq_saturatedFormulaTwo n k hn

example : saturatedFormulaTwo 1 0 = 1 := by decide +kernel
example : saturatedFormulaTwo 2 0 = 1 := by decide +kernel
example : saturatedFormulaTwo 3 0 = 0 := by decide +kernel

-- The index in the formula is an integer difference, not truncated natural subtraction.
example : intChoose 1 ((1 : ℤ) - 2 * 1 - 1) = 0 := by decide +kernel
example : saturatedFormulaTwo 1 1 = 0 := by decide +kernel
example : saturatedFormulaTwo 3 2 = 0 := by decide +kernel

-- The direct enumeration can find the only arc on three vertices and exclude the empty stack.
example : saturatedCount 2 3 1 = 1 := by
  rw [saturatedCount, structures_unit_eq]
  decide +kernel

example : saturatedCount 2 3 0 = 0 := by
  rw [saturatedCount, structures_unit_eq]
  decide +kernel

-- Four one-arc stacks are saturated on five vertices. The two remaining possible single
-- arcs occur in the nested two-arc stack, so neither is saturated by itself.
example : saturatedCount 2 5 1 = 4 := by
  rw [saturatedCount, structures_unit_eq]
  decide +kernel

example : saturatedCount 2 5 2 = 1 := by
  have h := saturatedCount_two_eq_saturatedFormulaTwo 5 2 (by decide)
  exact_mod_cast h.trans (by decide +kernel : saturatedFormulaTwo 5 2 = 1)
