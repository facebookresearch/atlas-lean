/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.AlphabeticMergePlan
meta import CSLibExt.Algorithms.Lean.DynamicProgramming.AlphabeticMergePlan
import Mathlib.Tactic.FinCases

/-! Exact costs, leaf order, empty input, earliest ties and invalid root records. -/

namespace CPythonListsort.AlphabeticMerge.Tests

open Cslib.Algorithms.Lean.OptimalBST

-- The only legal split of two leaves puts one on each side. Prove the numerical
-- formula from the certified root recurrence rather than unfolding the BST executor.
private theorem pairCost (x y : ℕ) : optimalAlphabeticMergeCost [x,y] = x + y := by
  let q : Vector ℕ 2 := #v[x,y]
  obtain ⟨r, _, _, _, eq, _⟩ := saved_split_spec q 0 1 (by decide)
  fin_cases r
  change optimalAlphabeticMergeCost [x,y] = optimalAlphabeticMergeCost [x] +
    optimalAlphabeticMergeCost [y] + (x + (y + 0)) at eq
  simpa only [optimalAlphabeticMergeCost_singleton, Nat.zero_add, Nat.add_zero] using eq

-- The two unit weights cannot merge first: the heavy middle run separates them.
-- Both legal splits cost 203; if reordering were allowed one could pay just 104.
private theorem separated : optimalAlphabeticMergeCost [1,100,1] = 203 := by
  let q : Vector ℕ 3 := #v[1,100,1]
  obtain ⟨r, _, _, _, eq, _⟩ := saved_split_spec q 0 2 (by decide)
  fin_cases r
  · change optimalAlphabeticMergeCost [1,100,1] = optimalAlphabeticMergeCost [1] +
      optimalAlphabeticMergeCost [100,1] + 102 at eq
    simpa only [optimalAlphabeticMergeCost_singleton, pairCost, Nat.reduceAdd] using eq
  · change optimalAlphabeticMergeCost [1,100,1] = optimalAlphabeticMergeCost [1,100] +
      optimalAlphabeticMergeCost [1] + 102 at eq
    simpa only [optimalAlphabeticMergeCost_singleton, pairCost, Nat.reduceAdd] using eq

example : (optimalPlan [1,100,1]).mergeCost = 203 ∧
    IsLeast {k | HasAlphabeticMergeCost [1,100,1] k} 203 := by
  have val := (optimalPlan_spec [1,100,1]).2.trans separated
  exact ⟨val, val ▸ optimalPlan_isLeast [1,100,1]⟩

-- The actual cost table charges one extra copy of all three weights.
example : (optimalBST (Vector.replicate 2 0) (#v[1,100,1] : Vector ℕ 3)).ret.1[0][2] = 305 := by
  have h := tableCost_eq_optimum_add_mass (#v[1,100,1] : Vector ℕ 3) 0 2 (by decide)
  change _ = optimalAlphabeticMergeCost [1,100,1] + 102 at h
  rw [separated] at h; exact h

private def require (p : Bool) (message : String) : IO Unit :=
  unless p do throw (IO.userError message)

-- Runtime tests inspect the actual returned shape, not merely a cost table entry.
private def checkPlans : IO Unit := do
  let leaf := MergeTree.leaf
  let fork := MergeTree.merge 0
  require (optimalPlan [] == .empty) "no runs"
  require (optimalPlan [0] == .tree (leaf 0)) "one zero run is not an empty plan"
  require (optimalPlan [8,3,2] == .tree (fork (leaf 8) (fork (leaf 3) (leaf 2)))) "left heavy"
  require (optimalPlan [2,3,8] == .tree (fork (fork (leaf 2) (leaf 3)) (leaf 8))) "right heavy"
  require (optimalPlan [0,0,0,0] == .tree (fork (leaf 0)
    (fork (leaf 0) (fork (leaf 0) (leaf 0))))) "earliest split on every tied interval"
  let mixed := optimalPlan [4,1,2,8,0]
  require (mixed.runLengths == [4,1,2,8,0] && mixed.mergeCost == 33) "interior subintervals"
  let q : Vector ℕ 3 := #v[1,100,1]
  let missing : Vector (Vector (Option (Fin 2)) 2) 2 := Vector.replicate 2 (Vector.replicate 2 none)
  require ((rebuild? q missing 2 0 2).isNone) "missing root"
  let invalid := missing.set 0 (#v[some (1 : Fin 2),none])
  require ((rebuild? q invalid 2 0 1).isNone) "root outside half-open key interval"
  require ((rebuild? q missing 0 2 2) == some (leaf 1)) "no root needed on diagonal"

#eval checkPlans

end CPythonListsort.AlphabeticMerge.Tests
