/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ParksPuzzleDefs
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.ParksPuzzle

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when the decided proposition holds. -/
private theorem dec_bitEncode (c r : ℕ) (i : ParksPuzzleInstance) :
    parksPuzzleDec c r (bitEncode i) = true ↔
      WellFormed i ∧ ParksPuzzleFeasible c r i := by
  simp [parksPuzzleDec, bitDecode_bitEncode]

/-- Short name for the instance type. -/
private abbrev Inst : Type := ParksPuzzleInstance

open Battleships (Near)

/-- A `1 × 1` board, one park. -/
private abbrev yes : ParksPuzzleInstance := [[0]]

/-- A `2 × 2` board with park `0` on the top row and park `1` on the bottom row. -/
private abbrev no : ParksPuzzleInstance := [[0, 0], [1, 1]]

/-- A missing square reads as park `0`. -/
example : park [[1]] (0, 5) = 0 ∧ park [[1]] (3, 0) = 0 := by decide

/-- The single tree solves the `(1, 1)` puzzle on `yes`. -/
private theorem yes_solves : Solves 1 1 yes {(0, 0)} := by
  refine ⟨by decide, by decide, by decide, by decide, fun x hx y hy hxy => ?_⟩
  simp only [Finset.mem_singleton] at hx hy
  exact absurd (hx.trans hy.symm) hxy

/-- The decision problem for `(1, 1)` accepts `yes`. -/
example : parksPuzzleDec 1 1 (bitEncode yes) = true := by
  refine (dec_bitEncode _ _ _).2 ⟨⟨by decide, by decide, by decide, by decide, fun k hk => ?_⟩,
    _, yes_solves⟩
  obtain rfl : k = 0 := by change k < 1 at hk; omega
  exact ⟨(0, 0), by decide, by decide, rfl⟩

/-- Any two squares of a `2 × 2` board are near each other. -/
private theorem near_two (a b : ℕ × ℕ) (ha1 : a.1 < 2) (ha2 : a.2 < 2) (hb1 : b.1 < 2)
    (hb2 : b.2 < 2) : Near a b := by
  unfold Near
  omega

/-- Each row needs a tree, and the two trees would be near each other. -/
private theorem no_infeasible : ¬ ParksPuzzleFeasible 1 1 no := by
  rintro ⟨T, hin, -, hrow, -, hnear⟩
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (by rw [hrow 0 (by decide)]; decide)
  obtain ⟨b, hb⟩ := Finset.card_pos.1 (by rw [hrow 1 (by decide)]; decide)
  simp only [Finset.mem_filter] at ha hb
  have hab : a ≠ b := fun h => by rw [h] at ha; omega
  obtain ⟨ha1, ha2⟩ := hin a ha.1
  obtain ⟨hb1, hb2⟩ := hin b hb.1
  exact hnear a ha.1 b hb.1 hab (near_two a b ha1 ha2 hb1 hb2)

/-- It rejects the well-formed instance `no` for `(1, 1)`. -/
example : WellFormed no ∧ parksPuzzleDec 1 1 (bitEncode no) = false := by
  refine ⟨⟨by decide, by decide, by decide, by decide, fun k hk => ?_⟩,
    by simp [parksPuzzleDec, bitDecode_bitEncode, no_infeasible]⟩
  change k < 2 at hk
  interval_cases k
  · exact ⟨(0, 0), by decide, by decide, rfl⟩
  · exact ⟨(1, 0), by decide, by decide, rfl⟩

/-- A park index above the number of rows is malformed; with `(c, r) = (0, 0)` no trees are
asked for, so the empty placement solves it. -/
example : ParksPuzzleFeasible 0 0 ([[5]] : Inst) ∧
    parksPuzzleDec 0 0 (bitEncode ([[5]] : Inst)) = false := by
  have hw : ¬ WellFormed ([[5]] : Inst) := fun h => absurd (h.2.2.2.1 [5] (by simp) 5 (by simp))
    (by decide)
  exact ⟨⟨∅, by simp, by simp, by simp, by simp, by simp⟩,
    by simp [parksPuzzleDec, bitDecode_bitEncode, hw]⟩

/-- A ragged board is malformed. -/
example : ¬ WellFormed ([[0], [1, 1]] : Inst) :=
  fun h => absurd (h.2.2.1 [1, 1] (by simp)) (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example (c r : ℕ) : parksPuzzleDec c r [true] = false := by
  have h : bitDecode (α := ParksPuzzleInstance) [true] = none := rfl
  simp [parksPuzzleDec, h]

end MetaMathlibExt.Complexity.NPComplete.ParksPuzzle
