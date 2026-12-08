/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.DosunFuwariDefs
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.DosunFuwari

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : DosunFuwariInstance) :
    dosunFuwariDec (bitEncode i) = true ↔ WellFormed i ∧ DosunFuwariFeasible i := by
  simp [dosunFuwariDec, bitDecode_bitEncode]

/-- One room of two cells, one above the other. -/
private abbrev tall : DosunFuwariInstance := [[1], [1]]

/-- One room of one cell. -/
private abbrev single : DosunFuwariInstance := [[1]]

/-- Room `1` split in two by a black cell. -/
private abbrev split : DosunFuwariInstance := [[1], [0], [1]]

/-- The balloon floats in the top cell and the iron ball sits in the bottom cell. -/
private theorem tall_feasible : DosunFuwariFeasible tall := by
  let top : Fin (rows tall) × Fin (cols tall) := (⟨0, by decide⟩, ⟨0, by decide⟩)
  let bottom : Fin (rows tall) × Fin (cols tall) := (⟨1, by decide⟩, ⟨0, by decide⟩)
  have hl : ∀ q : Fin (rows tall) × Fin (cols tall), label tall q = 1 := by
    rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    change a < 2 at ha
    change b < 1 at hb
    interval_cases a <;> interval_cases b <;> rfl
  refine ⟨{top}, {bottom}, Finset.disjoint_singleton.2 (by decide), fun p hp => ?_,
    fun p hp => ?_, fun p _ => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · rw [hl]; exact one_ne_zero
  · rw [hl]; exact one_ne_zero
  · simp [Finset.filter_singleton, hl]
  · rw [Finset.mem_singleton] at hp
    exact Or.inl (by rw [hp])
  · rw [Finset.mem_singleton] at hp
    exact Or.inl (by rw [hp]; rfl)

/-- The two cells of `tall` form one connected room. -/
private theorem tall_wellFormed : WellFormed tall := by
  refine ⟨by decide, by decide, by decide, fun p q _ _ => ?_⟩
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := p
  obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := q
  change a < 2 at ha
  change b < 1 at hb
  change c < 2 at hc
  change d < 1 at hd
  interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;>
    first
    | rfl
    | exact SimpleGraph.Adj.reachable (by
        simp [roomGraph, label, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj])

/-- The grid `single` has one cell. -/
private theorem single_cell (p q : Fin (rows single) × Fin (cols single)) : p = q := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := p
  obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := q
  change a < 1 at ha
  change b < 1 at hb
  change c < 1 at hc
  change d < 1 at hd
  obtain rfl : a = 0 := by omega
  obtain rfl : b = 0 := by omega
  obtain rfl : c = 0 := by omega
  obtain rfl : d = 0 := by omega
  rfl

/-- One cell cannot hold both the balloon and the iron ball of its room. -/
private theorem single_not_feasible : ¬ DosunFuwariFeasible single := by
  rintro ⟨B, I, hdisj, -, -, hcount, -⟩
  obtain ⟨hB, hI⟩ := hcount (⟨0, by decide⟩, ⟨0, by decide⟩) (by decide)
  obtain ⟨b, hb⟩ := Finset.card_pos.1 (lt_of_lt_of_eq Nat.one_pos hB.symm)
  obtain ⟨c, hc⟩ := Finset.card_pos.1 (lt_of_lt_of_eq Nat.one_pos hI.symm)
  rw [single_cell c b] at hc
  exact Finset.disjoint_left.1 hdisj (Finset.mem_filter.1 hb).1 (Finset.mem_filter.1 hc).1

/-- The decision problem accepts `tall`. -/
example : dosunFuwariDec (bitEncode tall) = true :=
  (dec_bitEncode _).2 ⟨tall_wellFormed, tall_feasible⟩

/-- It rejects `single`, a well-formed grid with a one-cell room. -/
example : WellFormed single ∧ dosunFuwariDec (bitEncode single) = false := by
  refine ⟨⟨by decide, by decide, by decide, fun p q _ _ => ?_⟩, by
    simp [dosunFuwariDec, bitDecode_bitEncode, single_not_feasible]⟩
  rw [single_cell p q]

/-- Feasibility counts objects per label, not per connected room: in `split` the two cells of
label `1` share one balloon and one iron ball, and only well formedness, which asks each room to
be connected, rejects it. -/
example : DosunFuwariFeasible split ∧ dosunFuwariDec (bitEncode split) = false := by
  have hw : ¬ WellFormed split := by
    rintro ⟨-, -, -, h⟩
    obtain ⟨w⟩ := h (⟨0, by decide⟩, ⟨0, by decide⟩) (⟨2, by decide⟩, ⟨0, by decide⟩)
      (by decide) (by decide)
    cases w with
    | @cons _ x _ hadj _ =>
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := x
      change a < 3 at ha
      change b < 1 at hb
      interval_cases a <;> interval_cases b <;>
        simp [roomGraph, label, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj] at hadj
  let top : Fin (rows split) × Fin (cols split) := (⟨0, by decide⟩, ⟨0, by decide⟩)
  let bottom : Fin (rows split) × Fin (cols split) := (⟨2, by decide⟩, ⟨0, by decide⟩)
  have hl : ∀ q : Fin (rows split) × Fin (cols split), label split q ≠ 0 → label split q = 1 := by
    rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ h
    change a < 3 at ha
    change b < 1 at hb
    interval_cases a <;> interval_cases b <;> simp_all [label]
  refine ⟨⟨{top}, {bottom}, Finset.disjoint_singleton.2 (by decide), fun p hp => ?_,
    fun p hp => ?_, fun p h => ?_, fun p hp => ?_, fun p hp => ?_⟩, by
    simp [dosunFuwariDec, bitDecode_bitEncode, hw]⟩
  · rw [Finset.mem_singleton] at hp
    rw [hp]; decide
  · rw [Finset.mem_singleton] at hp
    rw [hp]; decide
  · rw [hl p h]
    simp [Finset.filter_singleton, show label split top = 1 from rfl,
      show label split bottom = 1 from rfl]
  · rw [Finset.mem_singleton] at hp
    exact Or.inl (by rw [hp])
  · rw [Finset.mem_singleton] at hp
    exact Or.inl (by rw [hp]; rfl)

/-- A lone continuation bit is a truncated instance encoding. -/
example : dosunFuwariDec [true] = false := by
  have h : bitDecode (α := DosunFuwariInstance) [true] = none := rfl
  simp [dosunFuwariDec, h]

end MetaMathlibExt.Complexity.NPComplete.DosunFuwari
