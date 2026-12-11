/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.NetworkFitch
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

open Phylogenetics.EdgeSumParsimony

-- Disjoint singleton state sets require a union and one increment, not two singleton changes.
example : Network.fitchCombine ({({false} : Finset Bool)} + {({true} : Finset Bool)}) =
    (({false, true} : Finset Bool), 1) := by
  rw [Network.fitchCombine_binary]
  all_goals decide

-- A shared state instead gives the intersection and no increment.
example : Network.fitchCombine ({({false, true} : Finset Bool)} + {({true} : Finset Bool)}) =
    (({true} : Finset Bool), 0) := by
  rw [Network.fitchCombine_binary]
  all_goals decide

-- Both children (2 and 3) of vertex 0 are reticulate; both also have vertex 1 as a parent.
private def sisters : Network (Fin 6) where
  parent := ![none, none, some 0, some 0, some 2, some 3]
  retic := {2, 3}
  other := fun _ => some 1
  different := by
    rintro ⟨r, hr⟩
    rcases Finset.mem_insert.mp hr with h | h
    · subst r; decide +revert
    · obtain rfl := Finset.mem_singleton.mp h; decide +revert
  rank := fun v => v.elim 0 (fun w => w.succ)
  parent_lt := by intro w; fin_cases w <;> decide
  other_lt := by
    rintro ⟨r, hr⟩
    rcases Finset.mem_insert.mp hr with h | h
    · subst r; decide +revert
    · obtain rfl := Finset.mem_singleton.mp h; decide +revert

example : (2 : Fin 6) ∈ sisters.retic ∧ (3 : Fin 6) ∈ sisters.retic ∧
    sisters.parent 2 = some 0 ∧ sisters.parent 3 = some 0 := by decide

-- A single extension supplies both reticulation charges even in this network with sisters.
example (χ : {v // sisters.IsLeaf v} → Bool) :
    sisters.hardwiredCost χ (fun i j => ((if i = j then 0 else 1 : ℕ) : ℝ))
      (sisters.fitchExtension χ) = (sisters.fitchUB χ : ℝ) := (sisters.fitch_cost_eq_UB χ).1
