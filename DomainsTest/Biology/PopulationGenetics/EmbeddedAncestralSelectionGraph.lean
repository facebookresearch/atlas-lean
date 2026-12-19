/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.EmbeddedAncestralSelectionGraph

/-!
# Tests for the embedded ancestral selection graph

* the type of the root of the small trees under all leaf-type configurations, and the
  probabilities `H` and `H⋆` for the tree with one leaf, a marked vertex and a binary vertex;
* the forcing of the root type by the marks;
* the generator of the eASG process at a single line.
-/

open Domains.Biology.PopulationGenetics.EmbeddedAncestralSelectionGraph
open Domains.Biology.PopulationGenetics.EmbeddedAncestralSelectionGraph.Xi
open Domains.Biology.PopulationGenetics.EmbeddedAncestralSelectionGraph.Dir

namespace DomainsTest.Biology.PopulationGenetics.EmbeddedAncestralSelectionGraph

/-- The sum of a function over the subsets of a singleton. -/
theorem sum_powerset_singleton {α : Type*} [DecidableEq α] (a : α) (f : Finset α → ℝ) :
    ∑ S ∈ ({a} : Finset α).powerset, f S = f ∅ + f {a} := by
  have h := Finset.sum_powerset_insert (s := (∅ : Finset α)) (a := a) (f := f)
    (Finset.notMem_empty a)
  simpa [Finset.powerset_empty, add_comm] using h

/-- The sum of a function over the subsets of a pair. -/
theorem sum_powerset_pair {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b)
    (f : Finset α → ℝ) :
    ∑ S ∈ ({a, b} : Finset α).powerset, f S = f ∅ + f {b} + f {a} + f {a, b} := by
  have h := Finset.sum_powerset_insert (s := ({b} : Finset α)) (a := a) (f := f)
    (by simpa using hab)
  rw [sum_powerset_singleton] at h
  rw [show ({a, b} : Finset α) = insert a {b} from rfl, h]
  simp [sum_powerset_singleton]
  ring

/-- A single line has the unfit type with probability `z`. -/
example (z : ℝ) : (leaf : Xi).H z = z := by
  simp [Xi.H, Xi.leaves, Xi.rootType, Config.ofSet, sum_powerset_singleton]

/-- A deleterious mutation forces the unfit type, a beneficial mutation the fit type; the
ancestral type is still that of the leaf below. -/
example (z : ℝ) : (mark true leaf).H z = 1 := by
  simp [Xi.H, Xi.leaves, Xi.rootType, sum_powerset_singleton]

example (z : ℝ) : (mark false leaf).H z = 0 := by
  simp [Xi.H, Xi.leaves, Xi.rootType]

example (z : ℝ) : (mark true leaf).Hstar z = z := by
  simp [Xi.Hstar, Xi.leaves, Xi.ancType, Config.ofSet, Config.shift, sum_powerset_singleton]

/-- The probability of the unfit type at a binary branching is `z²`. -/
example (z : ℝ) : (bin leaf leaf).H z = z ^ 2 := by
  have h : (bin leaf leaf).leaves = {[left], [right]} := by decide
  rw [Xi.H, h, sum_powerset_pair (by decide)]
  simp [Xi.rootType, Config.ofSet, Config.shift]

/-- The same at a binary branching for the ancestral type: the incoming line is followed when it
is fit, so the ancestral type is unfit iff both lines are. -/
example (z : ℝ) : (bin leaf leaf).Hstar z = z ^ 2 := by
  have h : (bin leaf leaf).leaves = {[left], [right]} := by decide
  rw [Xi.Hstar, h, sum_powerset_pair (by decide)]
  simp [Xi.ancType, Xi.rootType, Config.ofSet, Config.shift]

/-! ### Pruned trees, pruning operations and stratification -/

example : IsPruned leaf := Or.inr (Or.inr IsPrunedCore.leaf)

example : IsPruned (ter (mark true leaf) leaf leaf) :=
  Or.inr (Or.inr (IsPrunedCore.terCross IsPrunedCore.leaf IsPrunedCore.leaf))

/-- A mark on a leaf that is not the left child of a ternary vertex is not allowed. -/
example : ¬ IsPruned (bin (mark true leaf) leaf) := by
  rintro (h | h | h)
  · cases h
  · cases h
  · cases h with
    | bin hl _ => cases hl

/-- A deleterious mutation on the only line gives `×`; a beneficial one gives `∘`. -/
example : (leaf : Xi).piCross [] = mark true leaf := by decide

example : (leaf : Xi).piCirc [] = mark false leaf := by decide

/-- At a binary branching, a deleterious mutation on the left line leaves the right subtree (the
root is a firewall of outdegree `2`), and a beneficial mutation gives `∘` (the region of the leaf
contains the root). -/
example : (bin leaf leaf).piCross [left] = leaf := by decide

example : (bin leaf leaf).piCirc [left] = mark false leaf := by decide

/-- At a ternary branching, the left line is a firewall (the left child of a vertex of outdegree
`3`), so a deleterious mutation on it marks it; on the middle line (not a firewall) the most recent
firewall is the root, of outdegree `3`, and the tree is replaced by its left child. -/
example : (ter leaf leaf leaf).piCross [left] = ter (mark true leaf) leaf leaf := by decide

example : (ter leaf leaf leaf).piCross [mid] = leaf := by decide

/-- A beneficial mutation on the middle line removes it: the ternary vertex becomes binary. -/
example : (ter leaf leaf leaf).piCirc [mid] = bin leaf leaf := by decide

example : (ter leaf leaf leaf).piCirc [right] = bin leaf leaf := by decide

/-- The unmarked leaves of a tree with a marked leaf. -/
example : (ter (mark true leaf) leaf leaf).unmarkedLeaves = {[mid], [right]} := by decide

/-- The stratification of the ternary tree: a root region of weight `1` with one secondary vertex
whose two children are regions of weight `1`; the probability `ℋ` equals `H`. -/
example (z : ℝ) : Ups.H (ter leaf leaf leaf).strat z = z * (1 - (1 - z) * (1 - z)) := by
  simp [Xi.strat, Xi.regionData, Ups.H, WTree.H, Kids.H, Kids.append]

example : (mark true leaf).strat = some WTree.zero := by
  simp [Xi.strat, Xi.regionData, WTree.zero]

example : (mark false leaf).strat = none := by
  simp [Xi.strat]

end DomainsTest.Biology.PopulationGenetics.EmbeddedAncestralSelectionGraph
