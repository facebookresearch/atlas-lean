/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MinBisectionCubicDefs

namespace MetaMathlibExt.Complexity.NPComplete.MinBisectionCubic

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MinBisection (MinBisectionInstance MinBisectionFeasible)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : MinBisectionInstance) :
    minBisectionCubicDec (bitEncode i) = true ↔ WellFormed i ∧ MinBisectionFeasible i := by
  simp [minBisectionCubicDec, bitDecode_bitEncode]

/-- The degree of a vertex of an edge-list graph counts the other vertices it is listed with. -/
private theorem degree_edgeGraph (n : ℕ) (es : List (ℕ × ℕ)) (v : Fin n)
    [Fintype ((Cslib.Complexity.Karp.edgeGraph n es).neighborSet v)] :
    (Cslib.Complexity.Karp.edgeGraph n es).degree v = (Finset.univ.filter fun w : Fin n =>
      v ≠ w ∧ (((v : ℕ), (w : ℕ)) ∈ es ∨ ((w : ℕ), (v : ℕ)) ∈ es)).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext w
  rw [SimpleGraph.mem_neighborFinset]
  simp [Cslib.Complexity.Karp.edgeGraph]

/-- If more than `K` entries cross the side `S`, the first `K + 1` of them form a crossing
sublist with `K + 1` entries. -/
private theorem crossing_cut (es : List (ℕ × ℕ)) (S : Finset ℕ) (K : ℕ)
    (h : K + 1 ≤ (es.filter fun e => (e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S)).length) :
    ∃ cut : List (ℕ × ℕ), cut.Sublist es ∧ cut.length = K + 1 ∧
      ∀ e ∈ cut, (e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S) := by
  refine ⟨(es.filter fun e => (e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S)).take (K + 1),
    (List.take_sublist _ _).trans List.filter_sublist, by rw [List.length_take]; omega,
    fun e he => ?_⟩
  simpa using (List.mem_filter.mp (List.mem_of_mem_take he)).2

/-- A crossing sublist lies inside the crossing entries, so at most that many entries cross. -/
private theorem no_crossing_cut (es : List (ℕ × ℕ)) (S : Finset ℕ) (K : ℕ)
    (h : (es.filter fun e => (e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S)).length ≤ K) :
    ¬ ∃ cut : List (ℕ × ℕ), cut.Sublist es ∧ cut.length = K + 1 ∧
      ∀ e ∈ cut, (e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S) := by
  rintro ⟨cut, hs, hlen, hc⟩
  have hf := hs.filter (fun e => decide ((e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S)))
  rw [List.filter_eq_self.mpr (fun e he => by simpa using hc e he)] at hf
  have := hf.length_le
  omega

/-- The edges of the complete graph on four vertices. -/
private abbrev k4 : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

open Classical in
/-- The complete graph on four vertices is 3-regular. -/
private theorem k4_regular : (Graph ((4, k4, 0) : MinBisectionInstance)).IsRegularOfDegree 3 := by
  intro v
  rw [Graph, degree_edgeGraph]
  revert v
  decide

/-- The complete graph on four vertices with bound `K` is well formed. -/
private theorem k4_wellFormed (K : ℕ) : WellFormed ((4, k4, K) : MinBisectionInstance) :=
  ⟨(show MinBisection.WellFormed ((4, k4, 0) : MinBisectionInstance) by
    unfold MinBisection.WellFormed; decide), k4_regular⟩

/-- Every bisection of the complete graph on four vertices crosses exactly four edges. -/
private theorem k4_cross : ∀ T ∈ (Finset.range 4).powersetCard 2,
    (k4.filter fun e => (e.1 ∈ T ∧ e.2 ∉ T) ∨ (e.1 ∉ T ∧ e.2 ∈ T)).length = 4 := by
  decide

/-- The bisection `{0, 1}` crosses four edges, meeting the bound `4`: the decision problem
accepts. -/
example : minBisectionCubicDec (bitEncode ((4, k4, 4) : MinBisectionInstance)) = true := by
  have hf : MinBisectionFeasible ((4, k4, 4) : MinBisectionInstance) :=
    ⟨{0, 1}, by decide, by decide,
      no_crossing_cut k4 {0, 1} 4 (k4_cross {0, 1} (by decide)).le⟩
  simp [minBisectionCubicDec, bitDecode_bitEncode, k4_wellFormed 4, hf]

/-- Every bisection crosses four edges, so the well-formed bound `3` is rejected. -/
example : minBisectionCubicDec (bitEncode ((4, k4, 3) : MinBisectionInstance)) = false := by
  have h : ¬ MinBisectionFeasible ((4, k4, 3) : MinBisectionInstance) := by
    rintro ⟨S, hS, hcard, hno⟩
    have hmem : S ∈ (Finset.range 4).powersetCard 2 :=
      Finset.mem_powersetCard.mpr ⟨fun v hv => Finset.mem_range.mpr (hS v hv), hcard⟩
    exact hno (crossing_cut k4 S 3 (k4_cross S hmem).ge)
  simp [minBisectionCubicDec, bitDecode_bitEncode, h]

/-- The single edge is a feasible MINIMUM BISECTION instance with bound `1`, but it is not
3-regular: the decision problem rejects it. -/
example : MinBisectionFeasible ((2, [(0, 1)], 1) : MinBisectionInstance) ∧
    minBisectionCubicDec (bitEncode ((2, [(0, 1)], 1) : MinBisectionInstance)) = false := by
  have h : ¬ WellFormed ((2, [(0, 1)], 1) : MinBisectionInstance) := by
    classical
    rintro ⟨-, hreg⟩
    have := hreg 0
    rw [Graph, degree_edgeGraph] at this
    revert this
    decide
  refine ⟨⟨{0}, by simp, by simp, no_crossing_cut _ {0} 1 (by decide)⟩, ?_⟩
  simp [minBisectionCubicDec, bitDecode_bitEncode, h]

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : minBisectionCubicDec [true] = false := by
  have h : bitDecode (α := MinBisectionInstance) [true] = none := rfl
  simp [minBisectionCubicDec, h]

end MetaMathlibExt.Complexity.NPComplete.MinBisectionCubic
