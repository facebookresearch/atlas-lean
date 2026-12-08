/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MakaroDefs
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.Makaro

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open DosunFuwari (DosunFuwariInstance label grid)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : MakaroInstance) :
    makaroDec (bitEncode i) = true ↔ WellFormed i ∧ MakaroFeasible i := by
  simp [makaroDec, bitDecode_bitEncode]

/-- Short name for the instance type. -/
private abbrev Inst : Type := MakaroInstance

/-- Two cells of a one-cell board are equal. -/
private theorem cell_eq {i : MakaroInstance} (hr : DosunFuwari.rows i.1 = 1)
    (hc : DosunFuwari.cols i.1 = 1) (p q : Cell i) : p = q :=
  Prod.ext (Fin.ext (by have := p.1.2; have := q.1.2; omega))
    (Fin.ext (by have := p.2.2; have := q.2.2; omega))

/-- A single room cell. -/
private abbrev yes : MakaroInstance := ([[1]], [[0]])

/-- A black cell whose arrow points left, off the board, beside a room cell. -/
private abbrev no : MakaroInstance := ([[0, 1]], [[3, 0]])

/-- The single room cell is well formed: every room cell reaches itself. -/
private theorem yes_wellFormed : WellFormed yes := by
  refine ⟨⟨by decide, by decide, by decide, fun p q _ _ => ?_⟩, by decide, by decide, by decide,
    fun p _ => ?_⟩
  · rw [cell_eq rfl rfl p q]
  · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := p
    obtain rfl : a = 0 := by change a < 1 at ha; omega
    obtain rfl : b = 0 := by change b < 1 at hb; omega
    rfl

/-- The room of one cell holds `1`. -/
private theorem yes_feasible : MakaroFeasible yes := by
  refine ⟨fun _ => 1, fun p _ => ⟨le_rfl, ?_⟩, fun p q _ _ hpq => absurd (cell_eq rfl rfl p q) hpq,
    fun p hp => ?_, fun p q h => absurd (cell_eq rfl rfl p q ▸ h) (SimpleGraph.irrefl _)⟩
  · have h : ∀ p : Cell yes, 1 ≤ roomSize yes p := by decide
    exact h p
  · have h : ∀ p : Cell yes, label yes.1 p ≠ 0 := by decide
    exact absurd hp (h p)

/-- The decision problem accepts `yes`. -/
example : makaroDec (bitEncode yes) = true := (dec_bitEncode _).2 ⟨yes_wellFormed, yes_feasible⟩

/-- The room of `no` is its right cell. -/
private theorem no_label (p : Cell no) : label no.1 p ≠ 0 ↔ (p.2 : ℕ) = 1 := by
  revert p
  decide

/-- `no` is well formed: its room is one cell, and the arrow grid has its shape. -/
private theorem no_wellFormed : WellFormed no := by
  refine ⟨⟨by decide, by decide, by decide, fun p q hp hpq => ?_⟩, by decide, by decide, by decide,
    fun p hp => ?_⟩
  · have hq : label no.1 q ≠ 0 := hpq ▸ hp
    rw [no_label] at hp hq
    have h1 : (p.1 : ℕ) < 1 := p.1.2
    have h2 : (q.1 : ℕ) < 1 := q.1.2
    rw [show p = q from Prod.ext (Fin.ext (by omega)) (Fin.ext (hp.trans hq.symm))]
  · rw [no_label] at hp
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := p
    obtain rfl : a = 0 := by change a < 1 at ha; omega
    simp only at hp
    subst hp
    rfl

/-- The arrow of the black cell points left, off the board, so it points at no cell. -/
private theorem no_infeasible : ¬ MakaroFeasible no := by
  rintro ⟨f, -, -, harrow, -⟩
  obtain ⟨q, hq, -⟩ := harrow (⟨0, by decide⟩, ⟨0, by decide⟩) (by decide)
  have h3 : arrow no (⟨0, by decide⟩, ⟨0, by decide⟩) = 3 := rfl
  rw [h3] at hq
  rcases hq with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, h⟩ <;> simp at h

/-- It rejects the well-formed instance `no`. -/
example : WellFormed no ∧ makaroDec (bitEncode no) = false :=
  ⟨no_wellFormed, by simp [makaroDec, bitDecode_bitEncode, no_infeasible]⟩

/-- A missing arrow reads as `0`: the single room cell with an empty arrow grid is solved by
`1`, but the arrow grid lacks its row and the instance is malformed. -/
example : MakaroFeasible (([[1]], []) : Inst) ∧
    makaroDec (bitEncode (([[1]], []) : Inst)) = false := by
  have hw : ¬ WellFormed (([[1]], []) : Inst) := fun h => absurd h.2.1 (by decide)
  refine ⟨⟨fun _ => 1, fun p _ => ⟨le_rfl, ?_⟩, fun p q _ _ hpq => absurd (cell_eq rfl rfl p q) hpq,
    fun p hp => ?_, fun p q h => absurd (cell_eq rfl rfl p q ▸ h) (SimpleGraph.irrefl _)⟩,
    by simp [makaroDec, bitDecode_bitEncode, hw]⟩
  · have h : ∀ p : Cell (([[1]], []) : Inst), 1 ≤ roomSize ([[1]], []) p := by decide
    exact h p
  · have h : ∀ p : Cell (([[1]], []) : Inst), label ([[1]] : DosunFuwariInstance) p ≠ 0 := by
      decide
    exact absurd hp (h p)

/-- A direction `4` is malformed. -/
example : ¬ WellFormed (([[0, 1]], [[4, 0]]) : Inst) := fun h => absurd h.2.2.2.1 (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : makaroDec [true] = false := by
  have h : bitDecode (α := MakaroInstance) [true] = none := rfl
  simp [makaroDec, h]

end MetaMathlibExt.Complexity.NPComplete.Makaro
