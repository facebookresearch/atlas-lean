/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SimpleMaxCutTwoIntervalDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutTwoInterval

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.MaxCut (MaxCutInstance MaxCutFeasible)
open MetaMathlibExt.Complexity.NPComplete.IntervalNumberAtMostK (IsMultipleIntervalGraph)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : MaxCutInstance) :
    simpleMaxCutTwoIntervalDec (bitEncode i) = true ↔
      WellFormed i ∧ SimpleMaxCutTwoIntervalFeasible i := by
  simp [simpleMaxCutTwoIntervalDec, bitDecode_bitEncode]

/-- The single edge `0 - 1` with bound `K`. -/
private abbrev edge (K : ℕ) : MaxCutInstance := (2, [(0, 1)], K)

/-- The triangle on `0, 1, 2` with bound `K`. -/
private abbrev triangle (K : ℕ) : MaxCutInstance := (3, [(0, 1), (1, 2), (0, 2)], K)

/-- A graph in which any two distinct vertices are adjacent is a `2`-interval graph: give every
vertex the interval `[0, 0]` twice. -/
private theorem twoInterval_of_adj {n : ℕ} (G : SimpleGraph (Fin n))
    (h : ∀ u v, u ≠ v → G.Adj u v) : IsMultipleIntervalGraph 2 G := by
  refine ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => le_rfl, fun u v huv => ?_⟩
  simp only [h u v huv, true_iff]
  exact ⟨0, by simp⟩

/-- The edge, with bound `1`, is well formed. -/
private theorem edge_wellFormed : WellFormed (edge 1) :=
  ⟨by unfold MaxCut.WellFormed; decide, twoInterval_of_adj _ fun u v h => by
    fin_cases u <;> fin_cases v <;> simp_all [Cslib.Complexity.Karp.edgeGraph],
    le_rfl, le_rfl⟩

/-- The side `{0}` cuts the edge; the decision problem accepts the edge with bound `1`. -/
example : simpleMaxCutTwoIntervalDec (bitEncode (edge 1)) = true := by
  have hf : SimpleMaxCutTwoIntervalFeasible (edge 1) :=
    ⟨{0}, by decide, [(0, 1)], by decide, by decide, by decide⟩
  simp [simpleMaxCutTwoIntervalDec, bitDecode_bitEncode, edge_wellFormed, hf]

/-- The triangle is a `2`-interval graph; with a bound between `1` and `3` it is well formed. -/
private theorem triangle_wellFormed (K : ℕ) (h1 : 1 ≤ K) (h3 : K ≤ 3) :
    WellFormed (triangle K) :=
  ⟨(by unfold MaxCut.WellFormed; decide : MaxCut.WellFormed (triangle 0)),
    twoInterval_of_adj _ fun u v h => by
      fin_cases u <;> fin_cases v <;> simp_all [Cslib.Complexity.Karp.edgeGraph],
    h1, h3⟩

/-- No cut of the triangle has size `3`: an odd cycle cannot have every edge crossing. -/
private theorem triangle_three_infeasible : ¬ SimpleMaxCutTwoIntervalFeasible (triangle 3) := by
  rintro ⟨S, -, cut, hsub, hlen, hcross⟩
  obtain rfl : cut = [(0, 1), (1, 2), (0, 2)] := hsub.eq_of_length_le (by simpa using hlen)
  have a := hcross (0, 1) (by simp)
  have b := hcross (1, 2) (by simp)
  have c := hcross (0, 2) (by simp)
  by_cases h0 : 0 ∈ S <;> by_cases h1 : 1 ∈ S <;> by_cases h2 : 2 ∈ S <;> simp_all

/-- The decision problem rejects the well-formed triangle with bound `3`. -/
example : WellFormed (triangle 3) ∧ simpleMaxCutTwoIntervalDec (bitEncode (triangle 3)) = false :=
  ⟨triangle_wellFormed 3 (by decide) le_rfl,
    by simp [simpleMaxCutTwoIntervalDec, bitDecode_bitEncode, triangle_three_infeasible]⟩

/-- Malformed: the bound `0`. The empty side meets it, so the feasibility predicate accepts the
triangle with bound `0`; the clause `1 ≤ K` rejects it. -/
example : SimpleMaxCutTwoIntervalFeasible (triangle 0) ∧
    simpleMaxCutTwoIntervalDec (bitEncode (triangle 0)) = false := by
  have hw : ¬ WellFormed (triangle 0) := fun h => absurd h.2.2.1 (by decide)
  exact ⟨⟨∅, by decide, [], by decide, by decide, by decide⟩,
    by simp [simpleMaxCutTwoIntervalDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: a bound above the number of edges. -/
example : ¬ WellFormed (triangle 4) := fun h => absurd h.2.2.2 (by decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : simpleMaxCutTwoIntervalDec [true] = false := by
  have h : bitDecode (α := MaxCutInstance) [true] = none := rfl
  simp [simpleMaxCutTwoIntervalDec, h]

end MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutTwoInterval
