/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.MultipartitePairingBudget
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fin.VecNotation

open MathlibExt.Complexity Finset
open scoped BigOperators

example := multipartite_pairing_budget.2

/-- Two classes of one item each: two oriented pairings. -/
example : orientedClassPairings (q := 2) 1 ![1, 1] = 2 := by decide +kernel

/-- Two items in one class cannot be paired. -/
example : orientedClassPairings (q := 1) 1 ![2] = 0 := by decide +kernel

/-- Unequal sizes: two unordered pairings, times $2^2\cdot 2!$. -/
example : orientedClassPairings (q := 3) 2 ![2, 1, 1] = 16 := by decide +kernel

/-- The bound applied to unequal class sizes. -/
example : (orientedClassPairings (q := 3) 2 ![2, 1, 1] : ℝ) ≤
    (4 * (1 - 1 / (3 : ℝ))) ^ 2 * ((2 : ℕ).factorial : ℝ) ^ 2 :=
  multipartite_pairing_budget.1 (by norm_num) ![2, 1, 1] (by decide +kernel)
