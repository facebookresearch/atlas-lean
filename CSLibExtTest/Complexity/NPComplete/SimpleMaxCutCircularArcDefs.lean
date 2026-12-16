/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SimpleMaxCutCircularArcDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutCircularArc

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MaxCut (MaxCutInstance MaxCutFeasible)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : MaxCutInstance) :
    simpleMaxCutCircularArcDec (bitEncode i) = true ↔ WellFormed i ∧ MaxCutFeasible i := by
  simp [simpleMaxCutCircularArcDec, bitDecode_bitEncode]

/-- An arc `(a, b)` with `a ≤ b` runs from `a` to `b`; with `a > b` it wraps past `0`. -/
example : CircularArcColoring.OnArc (1, 2) 2 ∧ ¬ CircularArcColoring.OnArc (1, 2) 0 ∧
    CircularArcColoring.OnArc (2, 0) 0 ∧ ¬ CircularArcColoring.OnArc (2, 0) 1 := by
  simp [CircularArcColoring.OnArc]

/-- A graph in which any two distinct vertices are adjacent is a circular-arc graph: every
vertex gets the one-point arc at `0` of a one-point circle. -/
private theorem complete_isCircularArc (i : MaxCutInstance)
    (h : ∀ u v : Fin i.1, u ≠ v → (DomaticNumber.Graph i).Adj u v) :
    DomaticNumberCircularArc.IsCircularArcGraph i :=
  ⟨1, fun _ => (0, 0), fun _ => ⟨Nat.one_pos, Nat.one_pos⟩, fun u v huv =>
    ⟨fun _ => ⟨0, by decide, by simp [CircularArcColoring.OnArc]⟩, fun _ => h u v huv⟩⟩

/-- The triangle on `0, 1, 2`. -/
private abbrev triangle (K : ℕ) : MaxCutInstance := (3, [(0, 1), (1, 2), (0, 2)], K)

/-- The triangle is a well-formed circular-arc instance for a positive bound. -/
private theorem triangle_wellFormed (K : ℕ) (hK : 0 < K) : WellFormed (triangle K) := by
  refine ⟨by unfold MaxCut.WellFormed; dsimp only; decide,
    complete_isCircularArc _ fun u v huv => ?_, hK⟩
  simp only [DomaticNumber.Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  fin_cases u <;> fin_cases v <;> simp_all

/-- Putting `0` on one side cuts the edges `{0, 1}` and `{0, 2}`: accepted with `K = 2`. -/
example : simpleMaxCutCircularArcDec (bitEncode (triangle 2)) = true := by
  have hf : MaxCutFeasible (triangle 2) :=
    ⟨{0}, by decide, [(0, 1), (0, 2)], by decide, le_rfl, by decide⟩
  simp [simpleMaxCutCircularArcDec, bitDecode_bitEncode, triangle_wellFormed 2 (by decide), hf]

/-- No split cuts all three edges of the triangle: going around it changes sides three times. -/
private theorem triangle_three_infeasible : ¬ MaxCutFeasible (triangle 3) := by
  rintro ⟨S, -, cut, hsub, hlen, hcross⟩
  rw [hsub.eq_of_length_le hlen] at hcross
  have h01 := hcross (0, 1) (by simp)
  have h12 := hcross (1, 2) (by simp)
  have h02 := hcross (0, 2) (by simp)
  dsimp only at h01 h12 h02
  by_cases a : 0 ∈ S <;> by_cases b : 1 ∈ S <;> by_cases c : 2 ∈ S <;> simp_all

/-- The decision problem rejects the well-formed triangle with `K = 3`. -/
example : WellFormed (triangle 3) ∧ simpleMaxCutCircularArcDec (bitEncode (triangle 3)) = false :=
  ⟨triangle_wellFormed 3 (by decide),
    by simp [simpleMaxCutCircularArcDec, bitDecode_bitEncode, triangle_three_infeasible]⟩

/-- The bound must be positive, although the empty cut meets `K = 0`. -/
example : MaxCutFeasible (triangle 0) ∧ ¬ WellFormed (triangle 0) :=
  ⟨⟨∅, by simp, [], List.nil_sublist _, le_rfl, by simp⟩, fun h => absurd h.2.2 (by decide)⟩

/-- An edge listed in both directions is malformed for the underlying MAXIMUM CUT instance. -/
example : ¬ WellFormed ((2, [(0, 1), (1, 0)], 1) : MaxCutInstance) := fun h =>
  absurd h.1 (by unfold MaxCut.WellFormed; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : simpleMaxCutCircularArcDec [true] = false := by
  have h : bitDecode (α := MaxCutInstance) [true] = none := rfl
  simp [simpleMaxCutCircularArcDec, h]

end MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutCircularArc
