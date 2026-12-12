/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.AdaptiveOracleAverage
import Mathlib.Tactic

namespace AdaptiveOracleAverageTest
open Complexity.AdaptiveOracleAverage Finset

-- One query on two points attains error 1/4. The all-zero oracle actually attains the bound.
example : |(run (fun _ : Bool ↦ 0) (midpoint {true})).1| = 1/4 := by
  change |(run (fun _ : Bool ↦ 0) (sweep _ _ _)).1| = _
  simp [toList_singleton, sweep, run, Fintype.card_bool]
  norm_num

-- The second query is selected from the first value. On the all-zero path both calls
-- name index zero, and changing all other answers to one does not affect that path.
private noncomputable def twice : Algorithm (Fin 4) := .query 0 fun y ↦
  .query (if y = 0 then 0 else 1) fun z ↦ .report ((y+z)/2)
example : run (fun _ ↦ 0) twice = (0,[0,0]) ∧
    run (fun i ↦ if i = 0 then 0 else 1) twice = (0,[0,0]) ∧
    run (fun i ↦ if i = 0 then 1 else 0) twice = (1/2,[0,1]) := by
  norm_num [twice,run]

-- Even on an oracle taking a genuinely non-Boolean value, quarter accuracy on every oracle
-- forces at least half of the eight inputs to be queried at distinct positions.
example (A : Algorithm (Fin 8)) (hA : ∀ f : Fin 8 → ℝ, (∀ i, f i ∈ Set.Icc 0 1) →
    |(run f A).1 - (∑ i, f i) / 8| ≤ 1/4) : 4 ≤ (run (fun _ ↦ 1/3) A).2.toFinset.card := by
  have h := required A (e := 1/4) (by simpa using hA) (fun _ ↦ 1/3) (by intro; constructor <;> norm_num)
  norm_num at h; exact_mod_cast (by linarith : (4 : ℝ) ≤ ((run (fun _ ↦ 1/3) A).2.toFinset.card : ℝ))

end AdaptiveOracleAverageTest
