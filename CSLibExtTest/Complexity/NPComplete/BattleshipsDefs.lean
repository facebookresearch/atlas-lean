/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.BattleshipsDefs

namespace MetaMathlibExt.Complexity.NPComplete.Battleships

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : BattleshipsInstance) :
    battleshipsDec (bitEncode i) = true ↔ WellFormed i ∧ BattleshipsFeasible i := by
  simp [battleshipsDec, bitDecode_bitEncode]

/-- One ship of length `1` on a `1 × 1` grid with tallies `1`. -/
private abbrev one : BattleshipsInstance := ([1], [1], [1], [])

/-- One ship of length `1` on a `1 × 1` grid with tallies `0`. -/
private abbrev zero : BattleshipsInstance := ([0], [0], [1], [])

/-- The ship of length `1` at `(0, 0)`. -/
private abbrev ship00 : List Ship := [((0, 0), false, 1)]

/-- The ship of length `1` at `(0, 0)` occupies exactly that cell. -/
private theorem occupied_ship00 (p : ℕ × ℕ) : Occupied ship00 p ↔ p = (0, 0) := by
  simp [Occupied, shipCells]

/-- The ship at `(0, 0)` solves the `1 × 1` grid with tallies `1`, and with any given cells that
lie outside the grid. -/
private theorem ship00_solves (G : List ((ℕ × ℕ) × Bool))
    (hG : ∀ c ∈ G, (Occupied ship00 c.1 ↔ c.2 = true)) :
    BattleshipsFeasible ([1], [1], [1], G) := by
  refine ⟨ship00, fun k => ?_, fun s hs => ?_, hG, fun a b hab => absurd (Fin.ext (by
    have := a.isLt; have := b.isLt; simp only [List.length_singleton] at *; omega)) hab,
    fun r => ?_, fun c => ?_⟩
  · cases k <;> simp
  · simp only [List.mem_singleton] at hs
    subst hs
    refine ⟨by decide, fun p hp => ?_⟩
    obtain ⟨t, ht, rfl⟩ := hp
    simp at ht ⊢
    omega
  · have : {c | c < ([1], [1], [1], G).2.1.length ∧ Occupied ship00 ((r : ℕ), c)} = {0} := by
      ext c
      simp [occupied_ship00]
    rw [this, Set.ncard_singleton]
    simp
  · have : {r | r < ([1], [1], [1], G).1.length ∧ Occupied ship00 (r, (c : ℕ))} = {0} := by
      ext r
      simp [occupied_ship00]
    rw [this, Set.ncard_singleton]
    simp

/-- A set of naturals below `n` with a member has positive size. -/
private theorem ncard_pos_of_mem {S : Set ℕ} (n : ℕ) (hS : ∀ c ∈ S, c < n) {c : ℕ} (hc : c ∈ S) :
    0 < S.ncard :=
  (Set.ncard_pos (Set.Finite.subset (Set.finite_lt_nat n) hS)).2 ⟨c, hc⟩

/-- With tallies `0` the one ship of the fleet, which must lie in the grid, breaks the row
tally. -/
private theorem zero_not_feasible : ¬ BattleshipsFeasible zero := by
  rintro ⟨P, hfleet, hin, -, -, hrow, -⟩
  have hpos : 0 < P.countP (fun s => decide (s.2.2 = 0 + 1)) := by rw [hfleet 0]; decide
  obtain ⟨⟨⟨a, b⟩, d, l⟩, hs, hlen⟩ := List.countP_pos_iff.1 hpos
  have hl : l = 1 := by simpa using hlen
  subst hl
  have hcell := (hin _ hs).2 (a, b) ⟨0, by simp, by cases d <;> simp⟩
  have ha : a < 1 := hcell.1
  have hb : b < 1 := hcell.2
  obtain rfl : a = 0 := by omega
  obtain rfl : b = 0 := by omega
  have hocc : Occupied P (0, 0) := ⟨_, hs, 0, by simp, by cases d <;> simp⟩
  have h : {c | c < zero.2.1.length ∧ Occupied P ((0 : ℕ), c)}.ncard = 0 := hrow ⟨0, by decide⟩
  have hp := ncard_pos_of_mem (S := {c | c < zero.2.1.length ∧ Occupied P ((0 : ℕ), c)})
    zero.2.1.length (fun c hc => hc.1) (c := 0) ⟨by decide, hocc⟩
  omega

/-- The decision problem accepts one ship of length `1` on the `1 × 1` grid with tallies `1`. -/
example : battleshipsDec (bitEncode one) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, ship00_solves [] (by simp)⟩

/-- It rejects one ship on the `1 × 1` grid with tallies `0`, a well-formed instance. -/
example : WellFormed zero ∧ battleshipsDec (bitEncode zero) = false :=
  ⟨by unfold WellFormed; decide, by
    simp [battleshipsDec, bitDecode_bitEncode, zero_not_feasible]⟩

/-- It rejects a malformed feasible instance: the given water cell `(5, 5)` lies outside the grid
and is not occupied, so the ship at `(0, 0)` still solves it, and only the range check rejects
it. -/
example : BattleshipsFeasible ([1], [1], [1], [((5, 5), false)]) ∧
    battleshipsDec (bitEncode (([1], [1], [1], [((5, 5), false)]) : BattleshipsInstance)) =
      false := by
  have hw : ¬ WellFormed (([1], [1], [1], [((5, 5), false)]) : BattleshipsInstance) := by
    unfold WellFormed; decide
  exact ⟨ship00_solves _ (by simp [occupied_ship00]), by
    simp [battleshipsDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: a cell given twice. -/
example :
    ¬ WellFormed (([1], [1], [1], [((0, 0), true), ((0, 0), true)]) : BattleshipsInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : battleshipsDec [true] = false := by
  have h : bitDecode (α := BattleshipsInstance) [true] = none := rfl
  simp [battleshipsDec, h]

end MetaMathlibExt.Complexity.NPComplete.Battleships
