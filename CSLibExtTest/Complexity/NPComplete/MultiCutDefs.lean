/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MultiCutDefs

namespace MetaMathlibExt.Complexity.NPComplete.MultiCut

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : MultiCutInstance) :
    multiCutDec (bitEncode i) = true ↔ WellFormed i ∧ MultiCutFeasible i := by
  simp [multiCutDec, bitDecode_bitEncode]

/-- Two vertices of a graph without edges are reachable only from themselves. -/
private theorem not_reachable_of_no_adj {n : ℕ} {G : SimpleGraph (Fin n)} (h : ∀ u v, ¬ G.Adj u v)
    {a b : Fin n} (hab : a ≠ b) : ¬ G.Reachable a b := by
  rintro ⟨p⟩
  cases p with
  | nil => exact hab rfl
  | cons hadj _ => exact h _ _ hadj

/-- Cutting the only edge separates `0` from `1`. -/
private theorem edge_feasible (w K : ℕ) (hw : w ≤ K) :
    MultiCutFeasible ((2, [(0, 1, w)], [(0, 1)], K) : MultiCutInstance) := by
  refine ⟨[(0, 1, w)], List.Sublist.refl _, by simpa using hw, fun p hp hs ht => ?_⟩
  simp only [List.mem_singleton] at hp
  subst hp
  exact not_reachable_of_no_adj
    (fun u v h => by rw [SimpleGraph.deleteEdges_adj] at h; exact h.2 h.1)
    (Fin.ne_of_val_ne (by simp))

/-- The single edge of weight `1` with the pair `(0, 1)` and bound `1`: accepted. -/
example : multiCutDec (bitEncode ((2, [(0, 1, 1)], [(0, 1)], 1) : MultiCutInstance)) = true := by
  have hw : WellFormed ((2, [(0, 1, 1)], [(0, 1)], 1) : MultiCutInstance) := by
    unfold WellFormed; decide
  simp [multiCutDec, bitDecode_bitEncode, hw, edge_feasible 1 1 le_rfl]

/-- Cutting the edge of weight `2` exceeds the bound `1`, and keeping it leaves `0` and `1`
connected: the well-formed instance is rejected. -/
example : WellFormed ((2, [(0, 1, 2)], [(0, 1)], 1) : MultiCutInstance) ∧
    multiCutDec (bitEncode ((2, [(0, 1, 2)], [(0, 1)], 1) : MultiCutInstance)) = false := by
  have h : ¬ MultiCutFeasible ((2, [(0, 1, 2)], [(0, 1)], 1) : MultiCutInstance) := by
    rintro ⟨C, hC, hw, hsep⟩
    rcases List.sublist_singleton.mp hC with rfl | rfl
    · apply hsep (0, 1) (by simp) (by decide) (by decide)
      refine SimpleGraph.Adj.reachable ?_
      simp [Graph, Cslib.Complexity.Karp.edgeGraph]
    · simp at hw
  exact ⟨by unfold WellFormed; decide, by simp [multiCutDec, bitDecode_bitEncode, h]⟩

/-- A pair with equal ends is well formed but can never be separated. -/
example : WellFormed ((2, [], [(0, 0)], 1) : MultiCutInstance) ∧
    ¬ MultiCutFeasible ((2, [], [(0, 0)], 1) : MultiCutInstance) :=
  ⟨by unfold WellFormed; decide, fun ⟨_, _, _, hsep⟩ =>
    hsep (0, 0) (by simp) (by decide) (by decide) (SimpleGraph.Reachable.refl _)⟩

/-- The bound must be positive: without edges the pair is already separated, but the bound `0`
is malformed. -/
example : MultiCutFeasible ((2, [], [(0, 1)], 0) : MultiCutInstance) ∧
    ¬ WellFormed ((2, [], [(0, 1)], 0) : MultiCutInstance) := by
  refine ⟨⟨[], List.Sublist.refl _, le_rfl, fun p hp hs ht => ?_⟩, by unfold WellFormed; decide⟩
  simp only [List.mem_singleton] at hp
  subst hp
  exact not_reachable_of_no_adj (fun u v h => by simp [Graph, Cslib.Complexity.Karp.edgeGraph] at h)
    (Fin.ne_of_val_ne (by simp))

/-- Pair ends must be vertices. -/
example : ¬ WellFormed ((2, [], [(0, 2)], 1) : MultiCutInstance) := by unfold WellFormed; decide

/-- An edge listed in both directions is malformed. -/
example : ¬ WellFormed ((2, [(0, 1, 1), (1, 0, 1)], [(0, 1)], 2) : MultiCutInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : multiCutDec [true] = false := by
  have h : bitDecode (α := MultiCutInstance) [true] = none := rfl
  simp [multiCutDec, h]

end MetaMathlibExt.Complexity.NPComplete.MultiCut
