/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SimpleMaxCutTripartiteDefs
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutTripartite

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.MaxCut (MaxCutInstance MaxCutFeasible)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : MaxCutInstance) :
    simpleMaxCutTripartiteDec (bitEncode i) = true ↔ WellFormed i ∧ MaxCutFeasible i := by
  simp [simpleMaxCutTripartiteDec, bitDecode_bitEncode]

/-- Adjacency in an edge-list graph is membership of either orientation. -/
private theorem edgeGraph_adj (n : ℕ) (es : List (ℕ × ℕ)) (u v : Fin n) :
    (Cslib.Complexity.Karp.edgeGraph n es).Adj u v ↔
      u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ es ∨ ((v : ℕ), (u : ℕ)) ∈ es) :=
  SimpleGraph.fromRel_adj _ _ _

/-- A cut is a sublist of the edges that cross `S`, so if no `S` below `n` crosses more than `b`
edges, no bound above `b` is met. -/
private theorem not_maxCut_of_le (i : MaxCutInstance) (b : ℕ)
    (h : ∀ S ∈ (Finset.range i.1).powerset, (i.2.1.filter fun e =>
      decide ((e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S))).length ≤ b)
    (hb : b < i.2.2) : ¬ MaxCutFeasible i := by
  rintro ⟨S, hS, cut, hsub, hK, hcross⟩
  have hf := hsub.filter (fun e => decide ((e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S)))
  rw [List.filter_eq_self.mpr fun e he => by simpa using hcross e he] at hf
  have := h S (Finset.mem_powerset.mpr fun v hv => Finset.mem_range.mpr (hS v hv))
  have := hf.length_le
  omega

/-- The empty cut meets the bound `0`. -/
private theorem maxCut_zero (n : ℕ) (es : List (ℕ × ℕ)) : MaxCutFeasible ((n, es,
    0) : MaxCutInstance) :=
  ⟨∅, by simp, [], List.nil_sublist _, le_rfl, by simp⟩

/-- The edge-list graph of `[(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2,
    3)]` on `4` vertices is complete. -/
private theorem k4_top : Cslib.Complexity.Karp.edgeGraph 4 [(0, 1), (0, 2), (0, 3), (1, 2), (1,
    3), (2, 3)] = ⊤ := by
  ext u v
  rw [edgeGraph_adj, SimpleGraph.top_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- The triangle is 3-colorable. -/
private theorem tri_col : (Cslib.Complexity.Karp.edgeGraph 3 [(0, 1), (1, 2), (0,
    2)]).Colorable 3 :=
  (Cslib.Complexity.Karp.edgeGraph 3 [(0, 1), (1, 2), (0, 2)]).colorable_of_fintype.mono (by simp)

/-- The triangle is cut by `{0}` in 2 edges: the decision problem
accepts the bound `2`. -/
example : simpleMaxCutTripartiteDec (bitEncode ((3, [(0, 1), (1, 2), (0, 2)],
    2) : MaxCutInstance)) = true := by
  have hw : WellFormed ((3, [(0, 1), (1, 2), (0, 2)], 2) : MaxCutInstance) :=
      ⟨by unfold MaxCut.WellFormed; decide, tri_col, by decide⟩
  have hf : MaxCutFeasible ((3, [(0, 1), (1, 2), (0, 2)], 2) : MaxCutInstance) := ⟨{0}, by decide,
      [(0, 1), (0, 2)], by decide, by decide, by decide⟩
  simp [simpleMaxCutTripartiteDec, bitDecode_bitEncode, hw, hf]

/-- No set of vertices cuts 3 edges of the triangle: the decision problem rejects the
bound `3`. -/
example : WellFormed ((3, [(0, 1), (1, 2), (0, 2)], 3) : MaxCutInstance) ∧
    simpleMaxCutTripartiteDec (bitEncode ((3, [(0, 1), (1, 2), (0, 2)],
        3) : MaxCutInstance)) = false := by
  have hf : ¬ MaxCutFeasible ((3, [(0, 1), (1, 2), (0, 2)], 3) : MaxCutInstance) :=
      not_maxCut_of_le _ 2 (by decide) (by decide)
  exact ⟨⟨by unfold MaxCut.WellFormed; decide, tri_col, by decide⟩,
      by simp [simpleMaxCutTripartiteDec, bitDecode_bitEncode, hf]⟩

/-- The empty cut meets `K = 0`, but `K` must be positive. -/
example : MaxCutFeasible ((3, [(0, 1), (1, 2), (0, 2)], 0) : MaxCutInstance) ∧ ¬ WellFormed ((3,
    [(0, 1), (1, 2), (0, 2)], 0) : MaxCutInstance) :=
  ⟨maxCut_zero _ _, fun h => absurd h.2.2 (by decide)⟩

/-- `K_4` is cut by `{0, 1}` in four edges, but it needs four colors: the decision problem rejects
it. -/
example : MaxCutFeasible ((4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)],
    4) : MaxCutInstance) ∧
    simpleMaxCutTripartiteDec (bitEncode ((4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)],
        4) : MaxCutInstance)) = false := by
  have hw : ¬ WellFormed ((4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)],
      4) : MaxCutInstance) := by
    rintro ⟨-, h, -⟩
    rw [k4_top] at h
    obtain ⟨c⟩ := h
    obtain ⟨a, b, hab, he⟩ := Fintype.exists_ne_map_eq_of_card_lt c (by simp)
    exact c.valid ((SimpleGraph.top_adj a b).2 hab) he
  exact ⟨⟨{0, 1}, by decide, [(0, 2), (0, 3), (1, 2), (1, 3)], by decide, by decide, by decide⟩,
      by simp [simpleMaxCutTripartiteDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : simpleMaxCutTripartiteDec [true] = false := by
  have h : bitDecode (α := MaxCutInstance) [true] = none := rfl
  simp [simpleMaxCutTripartiteDec, h]

end MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutTripartite
