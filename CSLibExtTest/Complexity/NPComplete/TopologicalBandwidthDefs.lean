/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TopologicalBandwidthDefs

namespace MetaMathlibExt.Complexity.NPComplete.TopologicalBandwidth

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.Bandwidth (BandwidthInstance)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : BandwidthInstance) :
    topologicalBandwidthDec (bitEncode i) = true ↔
      WellFormed i ∧ TopologicalBandwidthFeasible i := by
  simp [topologicalBandwidthDec, bitDecode_bitEncode]

/-- Two vertices joined by an edge, with bound `K`. -/
private abbrev edge (K : ℕ) : BandwidthInstance := (2, [(0, 1)], K)

/-- The star `K_{1,3}` with centre `0`, with bound `K`. -/
private abbrev star (K : ℕ) : BandwidthInstance := (4, [(0, 1), (0, 2), (0, 3)], K)

/-- Subdividing: the first edge gets the fresh vertices `3, 4`, the second none, and the third
the fresh vertex `5`, numbered on from where the first stopped. -/
example : subdivideEdges 3 [(0, 1), (1, 2), (2, 0)] [2, 0, 1] =
    [(0, 3), (3, 4), (4, 1), (1, 2), (2, 5), (5, 0)] := by decide

/-- `subdivide` adds the counts to the vertex count and keeps the bound. -/
example : subdivide (edge 7) [2] = (4, [(0, 2), (2, 3), (3, 1)], 7) := by decide

/-- A missing count ends the subdivision: edges without a count are dropped. -/
example : subdivideEdges 2 [(0, 1)] [] = [] := rfl

/-- Subdividing the edge twice gives the path `0 - 2 - 3 - 1`, laid out with bandwidth `1`; the
decision problem accepts the edge with bound `1`. -/
example : topologicalBandwidthDec (bitEncode (edge 1)) = true := by
  have hw : WellFormed (edge 1) := ⟨by unfold Bandwidth.WellFormed; decide, by decide⟩
  have hf : TopologicalBandwidthFeasible (edge 1) := ⟨[2], rfl, [0, 2, 3, 1], by decide, by decide⟩
  simp [topologicalBandwidthDec, bitDecode_bitEncode, hw, hf]

/-- The edge from `e.1` to the first vertex of its subdivided path: the fresh vertex `next`, or
`e.2` when the edge is not subdivided. -/
private theorem head_mem (next m : ℕ) (e : ℕ × ℕ) (rest : List (ℕ × ℕ)) :
    (e.1, if m = 0 then e.2 else next) ∈
      List.zip (e.1 :: List.range' next m) (List.range' next m ++ [e.2]) ++ rest := by
  cases m with
  | zero => simp
  | succ m => simp [List.range'_succ]

/-- Every subdivision of the star keeps three distinct neighbours of the centre, but bandwidth
`1` leaves room for only two vertices next to it. -/
private theorem star_one_infeasible : ¬ TopologicalBandwidthFeasible (star 1) := by
  rintro ⟨s, hs, perm, hp, hb⟩
  obtain ⟨m1, m2, m3, rfl⟩ : ∃ m1 m2 m3, s = [m1, m2, m3] := by
    match s, hs with
    | [m1, m2, m3], _ => exact ⟨m1, m2, m3, rfl⟩
  simp only [subdivide, subdivideEdges] at hb hp
  set x1 := if m1 = 0 then 1 else 4 with hx1
  set x2 := if m2 = 0 then 2 else 4 + m1 with hx2
  set x3 := if m3 = 0 then 3 else 4 + m1 + m2 with hx3
  have e1 := hb (0, x1) (head_mem 4 m1 (0, 1) _)
  have e2 := hb (0, x2) (List.mem_append_right _ (head_mem (4 + m1) m2 (0, 2) _))
  have e3 := hb (0, x3)
    (List.mem_append_right _ (List.mem_append_right _ (head_mem (4 + m1 + m2) m3 (0, 3) _)))
  have hmem : ∀ x, x < 4 + [m1, m2, m3].sum → x ∈ perm := fun x hx =>
    hp.symm.subset (List.mem_range.2 hx)
  have hsum : [m1, m2, m3].sum = m1 + m2 + m3 := by simp; omega
  have h0 : (0 : ℕ) ∈ perm := hmem 0 (by omega)
  have hne : ∀ a b, a ∈ perm → a ≠ b → perm.idxOf a ≠ perm.idxOf b := fun a b ha hab h =>
    hab ((List.idxOf_inj ha).1 h)
  have m1m : x1 ∈ perm := hmem x1 (by rw [hx1]; split_ifs <;> omega)
  have m2m : x2 ∈ perm := hmem x2 (by rw [hx2]; split_ifs <;> omega)
  have m3m : x3 ∈ perm := hmem x3 (by rw [hx3]; split_ifs <;> omega)
  have d01 := hne 0 x1 h0 (by rw [hx1]; split_ifs <;> omega)
  have d02 := hne 0 x2 h0 (by rw [hx2]; split_ifs <;> omega)
  have d03 := hne 0 x3 h0 (by rw [hx3]; split_ifs <;> omega)
  have d12 := hne x1 x2 m1m (by rw [hx1, hx2]; split_ifs <;> omega)
  have d13 := hne x1 x3 m1m (by rw [hx1, hx3]; split_ifs <;> omega)
  have d23 := hne x2 x3 m2m (by rw [hx2, hx3]; split_ifs <;> omega)
  simp only [Nat.dist] at e1 e2 e3
  omega

/-- The decision problem rejects the well-formed star with bound `1`. -/
example : WellFormed (star 1) ∧ topologicalBandwidthDec (bitEncode (star 1)) = false :=
  ⟨⟨by unfold Bandwidth.WellFormed; decide, by decide⟩,
    by simp [topologicalBandwidthDec, bitDecode_bitEncode, star_one_infeasible]⟩

/-- Malformed: the bound `0`. The feasibility predicate accepts the empty graph on one vertex
with bound `0`, but the clause `0 < K` rejects it. -/
example : TopologicalBandwidthFeasible ((1, [], 0) : BandwidthInstance) ∧
    topologicalBandwidthDec (bitEncode ((1, [], 0) : BandwidthInstance)) = false := by
  have hw : ¬ WellFormed ((1, [], 0) : BandwidthInstance) := fun h => absurd h.2 (by decide)
  exact ⟨⟨[], rfl, [0], by decide, by decide⟩,
    by simp [topologicalBandwidthDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : topologicalBandwidthDec [true] = false := by
  have h : bitDecode (α := BandwidthInstance) [true] = none := rfl
  simp [topologicalBandwidthDec, h]

end MetaMathlibExt.Complexity.NPComplete.TopologicalBandwidth
