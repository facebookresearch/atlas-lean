/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MinesweeperDefs

namespace MetaMathlibExt.Complexity.NPComplete.Minesweeper

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : MinesweeperInstance) :
    minesweeperDec (bitEncode i) = true ↔ WellFormed i ∧ MinesweeperFeasible i := by
  simp [minesweeperDec, bitDecode_bitEncode]

/-- Short name for the instance type. -/
private abbrev Inst : Type := MinesweeperInstance

/-- A `1 × 2` board with the clue `1` at `(0, 0)`. -/
private abbrev yes : MinesweeperInstance := (1, 2, [(0, 0, 1)])

/-- A `1 × 1` board with the clue `1` at its only cell. -/
private abbrev no : MinesweeperInstance := (1, 1, [(0, 0, 1)])

/-- One mine at `(0, 1)` explains the clue. -/
private theorem yes_feasible : MinesweeperFeasible yes :=
  ⟨[(0, 1)], by decide, by decide, by decide⟩

/-- The decision problem accepts `yes`. -/
example : minesweeperDec (bitEncode yes) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, yes_feasible⟩

/-- The only cell of the board holds the clue, so no mine can neighbour it. -/
private theorem no_infeasible : ¬ MinesweeperFeasible no := by
  rintro ⟨mines, -, hin, hclue⟩
  obtain ⟨hnot, hcount⟩ := hclue (0, 0, 1) (by simp)
  have hnil : mines = [] := List.eq_nil_iff_forall_not_mem.2 fun m hm => by
    obtain ⟨h1, h2⟩ := hin m hm
    obtain ⟨a, b⟩ := m
    simp only at h1 h2
    obtain rfl : a = 0 := by change a < 1 at h1; omega
    obtain rfl : b = 0 := by change b < 1 at h2; omega
    exact hnot hm
  subst hnil
  simp at hcount

/-- It rejects the well-formed instance `no`. -/
example : WellFormed no ∧ minesweeperDec (bitEncode no) = false :=
  ⟨by unfold WellFormed; decide, by simp [minesweeperDec, bitDecode_bitEncode, no_infeasible]⟩

/-- Only the eight surrounding cells count: a mine two columns away leaves the clue `0` true. -/
example : minesweeperDec (bitEncode ((1, 3, [(0, 0, 0)]) : Inst)) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, [(0, 2)], by decide, by decide, by decide⟩

/-- A clue outside the board is malformed; with no mines its count `0` holds, so the instance is
feasible. -/
example : MinesweeperFeasible ((1, 1, [(5, 5, 0)]) : Inst) ∧
    minesweeperDec (bitEncode ((1, 1, [(5, 5, 0)]) : Inst)) = false := by
  have hw : ¬ WellFormed ((1, 1, [(5, 5, 0)]) : Inst) := by unfold WellFormed; decide
  exact ⟨⟨[], by decide, by decide, by decide⟩, by simp [minesweeperDec, bitDecode_bitEncode, hw]⟩

/-- A clue above `8` is malformed. -/
example : ¬ WellFormed ((3, 3, [(1, 1, 9)]) : Inst) := by unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : minesweeperDec [true] = false := by
  have h : bitDecode (α := MinesweeperInstance) [true] = none := rfl
  simp [minesweeperDec, h]

end MetaMathlibExt.Complexity.NPComplete.Minesweeper
