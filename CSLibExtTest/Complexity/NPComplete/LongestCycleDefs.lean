/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.LongestCycleDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.LongestCycle

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- Adjacency in an edge-list graph, as a decidable condition on the list. -/
private theorem adj_iff (n : ℕ) (es : List (ℕ × ℕ)) (a b : Fin n) :
    (Cslib.Complexity.Karp.edgeGraph n es).Adj a b ↔
      a ≠ b ∧ (((a : ℕ), (b : ℕ)) ∈ es ∨ ((b : ℕ), (a : ℕ)) ∈ es) := by
  simp [Cslib.Complexity.Karp.edgeGraph]

/-- The triangle with length bound `K`. -/
private abbrev triangle (K : ℕ) : LongestCycleInstance := (3, [(0, 1), (1, 2), (2, 0)], K)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : LongestCycleInstance) :
    longestCycleDec (bitEncode i) = true ↔ WellFormed i ∧ LongestCycleFeasible i := by
  simp [longestCycleDec, bitDecode_bitEncode]

/-- The triangle `0, 1, 2` is a cycle of length `3`. -/
private theorem triangle3_feasible : LongestCycleFeasible (triangle 3) := by
  refine ⟨[0, 1, 2], by decide, le_rfl, le_rfl, fun j h => ?_, fun _ => ?_⟩
  · simp only [List.length_cons, List.length_nil] at h
    rcases j with _ | _ | j
    · simp [Graph, Cslib.Complexity.Karp.edgeGraph]
    · simp [Graph, Cslib.Complexity.Karp.edgeGraph]
    · omega
  · simp [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- The decision problem accepts the triangle with bound `3`. -/
example : longestCycleDec (bitEncode (triangle 3)) = true := by
  have hw : WellFormed (triangle 3) := by unfold WellFormed; decide
  simp [longestCycleDec, bitDecode_bitEncode, hw, triangle3_feasible]

/-- The bound is not constrained: bound `0` is well formed and the triangle still meets it. -/
private theorem triangle0_feasible : LongestCycleFeasible (triangle 0) := by
  refine ⟨[0, 1, 2], by decide, by decide, le_rfl, fun j h => ?_, fun _ => ?_⟩
  · simp only [List.length_cons, List.length_nil] at h
    rcases j with _ | _ | j
    · simp [Graph, Cslib.Complexity.Karp.edgeGraph]
    · simp [Graph, Cslib.Complexity.Karp.edgeGraph]
    · omega
  · simp [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- The decision problem accepts the triangle with bound `0`. -/
example : longestCycleDec (bitEncode (triangle 0)) = true := by
  have hw : WellFormed (triangle 0) := by unfold WellFormed; decide
  simp [longestCycleDec, bitDecode_bitEncode, hw, triangle0_feasible]

/-- A cycle on three vertices repeats no vertex, so it cannot have length `4`. -/
private theorem triangle4_infeasible : ¬ LongestCycleFeasible (triangle 4) := by
  rintro ⟨c, hnd, hK, -⟩
  have := hnd.length_le_card
  simp only [Fintype.card_fin] at this
  change 4 ≤ c.length at hK
  omega

/-- The decision problem rejects the well-formed triangle with bound `4`. -/
example : WellFormed (triangle 4) ∧ longestCycleDec (bitEncode (triangle 4)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [longestCycleDec, bitDecode_bitEncode, triangle4_infeasible]

/-- No three vertices of the path `0 - 1 - 2` are pairwise joined in a closed walk. -/
private theorem path_no_triangle : ∀ a b d : Fin 3,
    (((a : ℕ), (b : ℕ)) ∈ [(0, 1), (1, 2)] ∨ ((b : ℕ), (a : ℕ)) ∈ [(0, 1), (1, 2)]) →
    (((b : ℕ), (d : ℕ)) ∈ [(0, 1), (1, 2)] ∨ ((d : ℕ), (b : ℕ)) ∈ [(0, 1), (1, 2)]) →
    (((d : ℕ), (a : ℕ)) ∈ [(0, 1), (1, 2)] ∨ ((a : ℕ), (d : ℕ)) ∈ [(0, 1), (1, 2)]) → False := by
  intro a b d
  fin_cases a <;> fin_cases b <;> fin_cases d <;> simp

/-- A path on three vertices has no cycle at all, whatever the bound. -/
private theorem path_infeasible :
    ¬ LongestCycleFeasible ((3, [(0, 1), (1, 2)], 3) : LongestCycleInstance) := by
  rintro ⟨c, hnd, -, h3, hadj, hlast⟩
  have hlen : c.length ≤ 3 := by simpa using hnd.length_le_card
  obtain ⟨a, b, d, rfl⟩ : ∃ a b d, c = [a, b, d] := by
    match c, h3, hlen with
    | [a, b, d], _, _ => exact ⟨a, b, d, rfl⟩
  have h01 := hadj 0 (by simp)
  have h12 := hadj 1 (by simp)
  have h20 := hlast (by simp)
  simp only [Graph, adj_iff, List.getElem_cons_zero, List.getElem_cons_succ] at h01 h12 h20
  simp only [List.getLast_cons_cons, List.getLast_singleton, List.head_cons] at h20
  exact path_no_triangle a b d h01.2 h12.2 h20.2

/-- The decision problem rejects the well-formed path. -/
example : WellFormed ((3, [(0, 1), (1, 2)], 3) : LongestCycleInstance) ∧
    longestCycleDec (bitEncode ((3, [(0, 1), (1, 2)], 3) : LongestCycleInstance)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [longestCycleDec, bitDecode_bitEncode, path_infeasible]

/-- The triangle with one edge listed in both directions draws the same graph, so feasibility
alone holds. -/
private theorem doubled_feasible :
    LongestCycleFeasible ((3, [(0, 1), (1, 0), (1, 2), (2, 0)], 3) : LongestCycleInstance) := by
  refine ⟨[0, 1, 2], by decide, le_rfl, le_rfl, fun j h => ?_, fun _ => ?_⟩
  · simp only [List.length_cons, List.length_nil] at h
    rcases j with _ | _ | j
    · simp [Graph, Cslib.Complexity.Karp.edgeGraph]
    · simp [Graph, Cslib.Complexity.Karp.edgeGraph]
    · omega
  · simp [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- Well-formedness rejects the doubled edge, and so does the decision problem. -/
example : ¬ WellFormed ((3, [(0, 1), (1, 0), (1, 2), (2, 0)], 3) : LongestCycleInstance) ∧
    longestCycleDec
      (bitEncode ((3, [(0, 1), (1, 0), (1, 2), (2, 0)], 3) : LongestCycleInstance)) = false := by
  have hw : ¬ WellFormed ((3, [(0, 1), (1, 0), (1, 2), (2, 0)], 3) : LongestCycleInstance) := by
    unfold WellFormed; decide
  exact ⟨hw, by simp [longestCycleDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: a loop, and an endpoint out of range. -/
example : ¬ WellFormed ((3, [(1, 1)], 3) : LongestCycleInstance) ∧
    ¬ WellFormed ((3, [(0, 3)], 3) : LongestCycleInstance) := by
  constructor <;> (unfold WellFormed; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : longestCycleDec [true] = false := by
  have h : bitDecode (α := LongestCycleInstance) [true] = none := rfl
  simp [longestCycleDec, h]

end MetaMathlibExt.Complexity.NPComplete.LongestCycle
