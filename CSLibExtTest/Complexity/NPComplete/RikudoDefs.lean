/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.RikudoDefs

namespace MetaMathlibExt.Complexity.NPComplete.Rikudo

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : RikudoInstance) :
    rikudoDec (bitEncode i) = true ↔ WellFormed i ∧ RikudoFeasible i := by
  simp [rikudoDec, bitDecode_bitEncode]

/-- `HexAdj` relates the six neighbours of a hexagonal cell in axial coordinates. -/
example : HexAdj (1, 1) (2, 0) ∧ HexAdj (1, 1) (0, 2) ∧ ¬ HexAdj (1, 1) (2, 2) := by
  unfold HexAdj; decide

/-- Two neighbouring cells, numbered `1` and `2` in some order. -/
private abbrev two (gs : List (HexCell × ℕ)) : RikudoInstance := ([(0, 0), (1, 0)], gs, [])

/-- The two neighbouring cells induce a connected subgraph. -/
private theorem connected_two :
    (hexGraph.induce {c | c ∈ ([(0, 0), (1, 0)] : List HexCell)}).Connected := by
  have hadj : hexGraph.Adj (0, 0) (1, 0) := by
    simp only [hexGraph, SimpleGraph.fromRel_adj]
    exact ⟨by decide, Or.inl (by unfold HexAdj; decide)⟩
  have : Nonempty {c | c ∈ ([(0, 0), (1, 0)] : List HexCell)} := ⟨⟨(0, 0), by simp⟩⟩
  refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => ?_⟩
  simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · rfl
  · exact SimpleGraph.Adj.reachable (by simpa using hadj)
  · exact SimpleGraph.Adj.reachable (by simpa using hadj.symm)
  · rfl

/-- Numbering `(0, 0)` with `1` and `(1, 0)` with `2` solves the puzzle. -/
private theorem feasible_two (gs : List (HexCell × ℕ)) (hg : ∀ e ∈ gs, e = ((0, 0), 1)) :
    RikudoFeasible (two gs) := by
  refine ⟨fun c => if c = (0, 0) then 1 else 2, ⟨?_, ?_, ?_⟩, ?_, ?_, by simp⟩
  · intro c hc
    simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> simp
  · intro c hc d hd h
    simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hc hd
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> simp_all
  · intro y hy
    simp only [Set.mem_Icc, List.length_cons, List.length_nil] at hy
    rcases (show y = 1 ∨ y = 2 by omega) with rfl | rfl
    · exact ⟨(0, 0), by simp, by simp⟩
    · exact ⟨(1, 0), by simp, by simp⟩
  · intro c hc d hd h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc hd
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> simp_all
    unfold HexAdj; decide
  · intro e he
    rw [hg e he]
    simp

/-- Two neighbouring cells are numbered `1` and `2`. -/
example : rikudoDec (bitEncode (two [])) = true :=
  (dec_bitEncode _).2 ⟨⟨by decide, connected_two, by simp, by simp, by simp, by simp⟩,
    feasible_two _ (by simp)⟩

/-- A number gs twice for the same cell is malformed, although the numbering agrees. -/
example :
    RikudoFeasible (two [((0, 0), 1), ((0, 0), 1)]) ∧
      rikudoDec (bitEncode (two [((0, 0), 1), ((0, 0), 1)])) = false := by
  have hw : ¬ WellFormed (two [((0, 0), 1), ((0, 0), 1)]) :=
    fun h => absurd h.2.2.2.1 (by decide)
  exact ⟨feasible_two _ (by simp), by simp [rikudoDec, bitDecode_bitEncode, hw]⟩

/-- Three cells in a row with `1` in the middle: `2` and `3` would sit on the two ends, which are
not neighbours. -/
example : ¬ RikudoFeasible (([(0, 0), (1, 0), (2, 0)], [((1, 0), 1)], []) : RikudoInstance) := by
  rintro ⟨s, ⟨hmap, hinj, -⟩, hcons, hgiven, -⟩
  have h1 : s (1, 0) = 1 := hgiven ((1, 0), 1) (by simp)
  have h0 := hmap (show (0, 0) ∈ {c | c ∈ ([(0, 0), (1, 0), (2, 0)] : List HexCell)} by simp)
  have h2 := hmap (show (2, 0) ∈ {c | c ∈ ([(0, 0), (1, 0), (2, 0)] : List HexCell)} by simp)
  simp only [Set.mem_Icc, List.length_cons, List.length_nil] at h0 h2
  have n01 : s (0, 0) ≠ s (1, 0) := fun h => absurd (hinj (by simp) (by simp) h) (by decide)
  have n21 : s (2, 0) ≠ s (1, 0) := fun h => absurd (hinj (by simp) (by simp) h) (by decide)
  have n02 : s (0, 0) ≠ s (2, 0) := fun h => absurd (hinj (by simp) (by simp) h) (by decide)
  rcases (show s (0, 0) + 1 = s (2, 0) ∨ s (2, 0) + 1 = s (0, 0) by omega) with h | h
  · exact absurd (hcons _ (by simp) _ (by simp) h) (by unfold HexAdj; decide)
  · exact absurd (hcons _ (by simp) _ (by simp) h) (by unfold HexAdj; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : rikudoDec [true] = false := by
  have h : bitDecode (α := RikudoInstance) [true] = none := rfl
  simp [rikudoDec, h]

end MetaMathlibExt.Complexity.NPComplete.Rikudo
