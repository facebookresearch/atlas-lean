/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MinBisectionDefs

namespace MetaMathlibExt.Complexity.NPComplete.MinBisection

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : MinBisectionInstance) :
    minBisectionDec (bitEncode i) = true ↔ WellFormed i ∧ MinBisectionFeasible i := by
  simp [minBisectionDec, bitDecode_bitEncode]

/-- If more than `K` entries cross the side `S`, the first `K + 1` of them form a crossing
sublist with `K + 1` entries. -/
private theorem crossing_cut (es : List (ℕ × ℕ)) (S : Finset ℕ) (K : ℕ)
    (h : K + 1 ≤ (es.filter fun e => (e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S)).length) :
    ∃ cut : List (ℕ × ℕ), cut.Sublist es ∧ cut.length = K + 1 ∧
      ∀ e ∈ cut, (e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S) := by
  refine ⟨_, (List.take_sublist (K + 1) _).trans List.filter_sublist, by simp; omega,
    fun e he => ?_⟩
  simpa using (List.mem_filter.mp (List.mem_of_mem_take he)).2

/-- The side `{0}` of the single edge is crossed by one entry, so no two entries cross it. -/
private theorem edge_feasible : MinBisectionFeasible ((2, [(0, 1)], 1) : MinBisectionInstance) := by
  refine ⟨{0}, by simp, by simp, ?_⟩
  rintro ⟨cut, hs, hlen, -⟩
  have := hs.length_le
  simp only [List.length_cons, List.length_nil] at this hlen
  omega

/-- The single edge with bound `1` is well formed and feasible: the decision problem accepts. -/
example : minBisectionDec (bitEncode ((2, [(0, 1)], 1) : MinBisectionInstance)) = true := by
  have hw : WellFormed ((2, [(0, 1)], 1) : MinBisectionInstance) := by unfold WellFormed; decide
  simp [minBisectionDec, bitDecode_bitEncode, hw, edge_feasible]

/-- Every bisection of the single edge separates its endpoints, so the bound `0` is infeasible. -/
private theorem edge_not_feasible_zero :
    ¬ MinBisectionFeasible ((2, [(0, 1)], 0) : MinBisectionInstance) := by
  rintro ⟨S, hS, hcard, hno⟩
  change S.card = 1 at hcard
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard
  have ha : a < 2 := hS a (by simp)
  apply hno
  rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl
  · exact ⟨[(0, 1)], List.Sublist.refl _, rfl, by decide⟩
  · exact ⟨[(0, 1)], List.Sublist.refl _, rfl, by decide⟩

/-- The single edge with bound `0` is well formed but rejected. -/
example : WellFormed ((2, [(0, 1)], 0) : MinBisectionInstance) ∧
    minBisectionDec (bitEncode ((2, [(0, 1)], 0) : MinBisectionInstance)) = false :=
  ⟨by unfold WellFormed; decide, by
    simp [minBisectionDec, bitDecode_bitEncode, edge_not_feasible_zero]⟩

/-- The star with centre `0` and leaves `1, 2, 3`. -/
private abbrev star : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3)]

/-- The side `{1}` is crossed by one edge, but it is not a bisection: two vertices must be on
each side, and every such split of the star crosses at least two edges. -/
private theorem star_not_feasible :
    ¬ MinBisectionFeasible ((4, star, 1) : MinBisectionInstance) := by
  rintro ⟨S, hS, hcard, hno⟩
  have hmem : S ∈ (Finset.range 4).powersetCard 2 :=
    Finset.mem_powersetCard.mpr ⟨fun v hv => Finset.mem_range.mpr (hS v hv), hcard⟩
  have key : ∀ T ∈ (Finset.range 4).powersetCard 2,
      2 ≤ (star.filter fun e => (e.1 ∈ T ∧ e.2 ∉ T) ∨ (e.1 ∉ T ∧ e.2 ∈ T)).length := by
    decide
  exact hno (crossing_cut star S 1 (key S hmem))

/-- The well-formed star with bound `1` is rejected. -/
example : WellFormed ((4, star, 1) : MinBisectionInstance) ∧
    minBisectionDec (bitEncode ((4, star, 1) : MinBisectionInstance)) = false :=
  ⟨by unfold WellFormed; decide, by
    simp [minBisectionDec, bitDecode_bitEncode, star_not_feasible]⟩

/-- An odd vertex count is malformed, although one vertex with the empty side is feasible. -/
example : MinBisectionFeasible ((1, [], 0) : MinBisectionInstance) ∧
    minBisectionDec (bitEncode ((1, [], 0) : MinBisectionInstance)) = false := by
  have h : ¬ WellFormed ((1, [], 0) : MinBisectionInstance) := by unfold WellFormed; decide
  refine ⟨⟨∅, by simp, rfl, ?_⟩, by simp [minBisectionDec, bitDecode_bitEncode, h]⟩
  rintro ⟨cut, hs, hlen, -⟩
  simp [List.sublist_nil.mp hs] at hlen

/-- Entries are counted: an edge listed in both directions is malformed, and both entries cross
every bisection, so the bound `1` is infeasible. -/
example : ¬ WellFormed ((2, [(0, 1), (1, 0)], 1) : MinBisectionInstance) ∧
    ¬ MinBisectionFeasible ((2, [(0, 1), (1, 0)], 1) : MinBisectionInstance) := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  rintro ⟨S, hS, hcard, hno⟩
  change S.card = 1 at hcard
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard
  have ha : a < 2 := hS a (by simp)
  apply hno
  rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl
  · exact ⟨[(0, 1), (1, 0)], List.Sublist.refl _, rfl, by decide⟩
  · exact ⟨[(0, 1), (1, 0)], List.Sublist.refl _, rfl, by decide⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : minBisectionDec [true] = false := by
  have h : bitDecode (α := MinBisectionInstance) [true] = none := rfl
  simp [minBisectionDec, h]

end MetaMathlibExt.Complexity.NPComplete.MinBisection
