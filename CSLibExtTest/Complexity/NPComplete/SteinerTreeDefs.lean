/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SteinerTreeDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.SteinerTree

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : SteinerTreeInstance) :
    steinerTreeDec (bitEncode i) = true ↔ WellFormed i ∧ SteinerTreeFeasible i := by
  simp [steinerTreeDec, bitDecode_bitEncode]

/-- A vertex with no neighbour is reachable only from itself. -/
private theorem not_reachable_of_isolated {V : Type*} {G : SimpleGraph V} {a b : V}
    (hab : a ≠ b) (hb : ∀ x, ¬ G.Adj b x) : ¬ G.Reachable a b := by
  rintro ⟨p⟩
  have key : ∀ q : G.Walk b a, False := fun q => by
    cases q with
    | nil => exact hab rfl
    | cons h _ => exact hb _ h
  exact key p.reverse

/-- The path `0 - 1 - 2` with unit weights, terminals `0` and `2`, and budget `K`. -/
private abbrev path (K : ℕ) : SteinerTreeInstance := (3, [(0, 1, 1), (1, 2, 1)], [0, 2], K)

/-- Both edges of the path join its two terminals at cost `2`. -/
private theorem path_feasible : SteinerTreeFeasible (path 2) := by
  refine ⟨[(0, 1, 1), (1, 2, 1)], List.Sublist.refl _, by decide, by decide, ?_⟩
  have h01 : (SteinerTree.Graph (path 2) [(0, 1, 1), (1, 2, 1)]).Adj 0 1 := by
    simp only [SteinerTree.Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    decide
  have h12 : (SteinerTree.Graph (path 2) [(0, 1, 1), (1, 2, 1)]).Adj 1 2 := by
    simp only [SteinerTree.Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    decide
  intro a ha _ b hb _
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact .refl _
  · exact h01.reachable.trans h12.reachable
  · exact (h01.reachable.trans h12.reachable).symm
  · exact .refl _

/-- With budget `1` at most one unit edge is kept, which leaves `0` or `2` isolated. -/
private theorem path_not_feasible : ¬ SteinerTreeFeasible (path 1) := by
  rintro ⟨T, hT, hw, -, hr⟩
  have h := hr 0 (by simp) (by decide) 2 (by simp) (by decide)
  have hm : T ∈ ([(0, 1, 1), (1, 2, 1)] : List (ℕ × ℕ × ℕ)).sublists := List.mem_sublists.2 hT
  rw [show ([(0, 1, 1), (1, 2, 1)] : List (ℕ × ℕ × ℕ)).sublists =
    [[], [(0, 1, 1)], [(1, 2, 1)], [(0, 1, 1), (1, 2, 1)]] from rfl] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact not_reachable_of_isolated (by decide) (fun x => by
      fin_cases x <;> simp [SteinerTree.Graph, Cslib.Complexity.Karp.edgeGraph]) h
  · exact not_reachable_of_isolated (by decide) (fun x => by
      fin_cases x <;> simp [SteinerTree.Graph, Cslib.Complexity.Karp.edgeGraph]) h
  · exact not_reachable_of_isolated (by decide) (fun x => by
      fin_cases x <;> simp [SteinerTree.Graph, Cslib.Complexity.Karp.edgeGraph]) h.symm
  · exact absurd hw (by decide)

/-- Both edges of the path join the terminals within budget `2`: accepted. -/
example : steinerTreeDec (bitEncode (path 2)) = true := by
  have hw : WellFormed (path 2) := by unfold WellFormed; decide
  simp [steinerTreeDec, bitDecode_bitEncode, hw, path_feasible]

/-- With budget `1` one edge cannot join the terminals: the well-formed instance is rejected. -/
example : WellFormed (path 1) ∧ steinerTreeDec (bitEncode (path 1)) = false :=
  ⟨by unfold WellFormed; decide, by simp [steinerTreeDec, bitDecode_bitEncode, path_not_feasible]⟩

/-- Weights count: with weight `2` on each edge, budget `2` no longer suffices, although the
same edges join the terminals. -/
example : ¬ SteinerTreeFeasible ((3, [(0, 1, 2), (1, 2, 2)], [0, 2], 2) : SteinerTreeInstance) := by
  rintro ⟨T, hT, hw, -, hr⟩
  have h := hr 0 (by simp) (by decide) 2 (by simp) (by decide)
  have hm : T ∈ ([(0, 1, 2), (1, 2, 2)] : List (ℕ × ℕ × ℕ)).sublists := List.mem_sublists.2 hT
  rw [show ([(0, 1, 2), (1, 2, 2)] : List (ℕ × ℕ × ℕ)).sublists =
    [[], [(0, 1, 2)], [(1, 2, 2)], [(0, 1, 2), (1, 2, 2)]] from rfl] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact not_reachable_of_isolated (by decide) (fun x => by
      fin_cases x <;> simp [SteinerTree.Graph, Cslib.Complexity.Karp.edgeGraph]) h
  · exact not_reachable_of_isolated (by decide) (fun x => by
      fin_cases x <;> simp [SteinerTree.Graph, Cslib.Complexity.Karp.edgeGraph]) h
  · exact not_reachable_of_isolated (by decide) (fun x => by
      fin_cases x <;> simp [SteinerTree.Graph, Cslib.Complexity.Karp.edgeGraph]) h.symm
  · exact absurd hw (by decide)

/-- A zero-weight edge is malformed, although it joins its two terminals at no cost. -/
example : SteinerTreeFeasible ((2, [(0, 1, 0)], [0, 1], 0) : SteinerTreeInstance) ∧
    steinerTreeDec (bitEncode ((2, [(0, 1, 0)], [0, 1], 0) : SteinerTreeInstance)) = false := by
  have hw : ¬ WellFormed ((2, [(0, 1, 0)], [0, 1], 0) : SteinerTreeInstance) := by
    unfold WellFormed; decide
  have h01 : (SteinerTree.Graph ((2, [(0, 1, 0)], [0, 1], 0) : SteinerTreeInstance)
      [(0, 1, 0)]).Adj 0 1 := by
    simp only [SteinerTree.Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    decide
  refine ⟨⟨[(0, 1, 0)], List.Sublist.refl _, by decide, by decide, ?_⟩,
    by simp [steinerTreeDec, bitDecode_bitEncode, hw]⟩
  intro a ha _ b hb _
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact .refl _
  · exact h01.reachable
  · exact h01.reachable.symm
  · exact .refl _

/-- Two entries with the same endpoints in opposite orders are malformed, even with different
weights. -/
example : ¬ WellFormed ((2, [(0, 1, 1), (1, 0, 2)], [0, 1], 1) : SteinerTreeInstance) := by
  unfold WellFormed; decide

/-- A repeated terminal is malformed, although the one terminal is reachable from itself. -/
example : SteinerTreeFeasible ((1, [], [0, 0], 0) : SteinerTreeInstance) ∧
    ¬ WellFormed ((1, [], [0, 0], 0) : SteinerTreeInstance) := by
  refine ⟨⟨[], List.Sublist.slnil, by decide, by decide, fun a ha _ b hb _ => ?_⟩,
    by unfold WellFormed; decide⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at ha hb
  subst ha hb
  exact .refl _

/-- A terminal outside the vertices makes the instance both malformed and infeasible. -/
example : ¬ WellFormed ((1, [], [3], 0) : SteinerTreeInstance) ∧
    ¬ SteinerTreeFeasible ((1, [], [3], 0) : SteinerTreeInstance) :=
  ⟨by unfold WellFormed; decide, fun ⟨_, _, _, h, _⟩ => absurd (h 3 (by simp)) (by decide)⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : steinerTreeDec [true] = false := by
  have h : bitDecode (α := SteinerTreeInstance) [true] = none := rfl
  simp [steinerTreeDec, h]

end MetaMathlibExt.Complexity.NPComplete.SteinerTree
