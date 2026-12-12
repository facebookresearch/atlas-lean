/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SimpleMaxCutCubicDefs
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutCubic

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.MaxCut (MaxCutInstance MaxCutFeasible)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : MaxCutInstance) :
    simpleMaxCutCubicDec (bitEncode i) = true ↔ WellFormed i ∧ MaxCutFeasible i := by
  simp [simpleMaxCutCubicDec, bitDecode_bitEncode]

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

/-- The degree of a vertex counts the other vertices listed with it in either orientation. -/
private theorem degree_eq (n : ℕ) (es : List (ℕ × ℕ)) (v : Fin n)
    [Fintype ((Cslib.Complexity.Karp.edgeGraph n es).neighborSet v)] :
    (Cslib.Complexity.Karp.edgeGraph n es).degree v = (Finset.univ.filter fun w : Fin n =>
      v ≠ w ∧ (((v : ℕ), (w : ℕ)) ∈ es ∨ ((w : ℕ), (v : ℕ)) ∈ es)).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext w
  simp [edgeGraph_adj]

open Classical in
/-- `K_4` is cubic. -/
private theorem k4_cubic : (Cslib.Complexity.Karp.edgeGraph 4 [(0, 1), (0, 2), (0, 3), (1, 2), (1,
    3), (2, 3)]).IsRegularOfDegree 3 := by
  intro v
  rw [degree_eq]
  revert v
  decide

/-- The complete graph `K_4` is cut by `{0, 1}` in 4 edges: the decision problem
accepts the bound `4`. -/
example : simpleMaxCutCubicDec (bitEncode ((4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)],
    4) : MaxCutInstance)) = true := by
  have hw : WellFormed ((4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)],
      4) : MaxCutInstance) := ⟨by unfold MaxCut.WellFormed; decide, k4_cubic, by decide⟩
  have hf : MaxCutFeasible ((4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)],
      4) : MaxCutInstance) := ⟨{0, 1}, by decide, [(0, 2), (0, 3), (1, 2), (1, 3)], by decide,
          by decide, by decide⟩
  simp [simpleMaxCutCubicDec, bitDecode_bitEncode, hw, hf]

/-- No set of vertices cuts 5 edges of the complete graph `K_4`: the decision problem rejects the
bound `5`. -/
example : WellFormed ((4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)],
    5) : MaxCutInstance) ∧ simpleMaxCutCubicDec (bitEncode ((4, [(0, 1), (0, 2), (0, 3), (1, 2),
        (1, 3), (2, 3)], 5) : MaxCutInstance)) = false := by
  have hf : ¬ MaxCutFeasible ((4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)],
      5) : MaxCutInstance) := not_maxCut_of_le _ 4 (by decide) (by decide)
  exact ⟨⟨by unfold MaxCut.WellFormed; decide, k4_cubic, by decide⟩,
      by simp [simpleMaxCutCubicDec, bitDecode_bitEncode, hf]⟩

/-- The empty cut meets `K = 0`, but `K` must be positive. -/
example : MaxCutFeasible ((4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)],
    0) : MaxCutInstance) ∧ ¬ WellFormed ((4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)],
        0) : MaxCutInstance) :=
  ⟨maxCut_zero _ _, fun h => absurd h.2.2 (by decide)⟩

open Classical in
/-- The triangle is cut by `{0}` in two edges, but its degrees are `2`, not `3`: the decision
problem rejects it. -/
example : MaxCutFeasible ((3, [(0, 1), (1, 2), (0, 2)], 2) : MaxCutInstance) ∧
    simpleMaxCutCubicDec (bitEncode ((3, [(0, 1), (1, 2), (0, 2)],
        2) : MaxCutInstance)) = false := by
  have hw : ¬ WellFormed ((3, [(0, 1), (1, 2), (0, 2)], 2) : MaxCutInstance) := by
    rintro ⟨-, h, -⟩
    have := h 0
    rw [degree_eq] at this
    revert this
    decide
  exact ⟨⟨{0}, by decide, [(0, 1), (0, 2)], by decide, by decide, by decide⟩,
      by simp [simpleMaxCutCubicDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : simpleMaxCutCubicDec [true] = false := by
  have h : bitDecode (α := MaxCutInstance) [true] = none := rfl
  simp [simpleMaxCutCubicDec, h]

end MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutCubic
