/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ChocoBananaDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.ChocoBanana

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : ChocoBananaInstance) :
    chocoBananaDec (bitEncode i) = true ↔ WellFormed i ∧ ChocoBananaFeasible i := by
  simp [chocoBananaDec, bitDecode_bitEncode]

/-- In a one-cell grid every connected area is the whole grid. -/
private theorem area_one (black : Fin 1 × Fin 1 → Bool) (p : Fin 1 × Fin 1) :
    area black p = Set.univ :=
  Set.eq_univ_of_forall fun q => by
    rw [Subsingleton.elim q p]
    exact SimpleGraph.ConnectedComponent.connectedComponentMk_mem

/-- The one-cell grid is a rectangle. -/
private theorem univ_rectangle : IsRectangle (Set.univ : Set (Fin 1 × Fin 1)) :=
  ⟨0, 0, 0, 0, le_rfl, le_rfl, by
    ext ⟨a, b⟩
    fin_cases a; fin_cases b
    simp⟩

/-- The decision problem accepts the one-cell grid with the number `1`: paint it black. -/
example : chocoBananaDec (bitEncode ([[1]] : ChocoBananaInstance)) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, fun _ => true,
    fun (p : Fin 1 × Fin 1) _ => show IsRectangle (area (fun _ : Fin 1 × Fin 1 => true) p) by
      rw [area_one]; exact univ_rectangle,
    fun p h => absurd h (by simp),
    fun (p : Fin 1 × Fin 1) _ => show (area (fun _ : Fin 1 × Fin 1 => true) p).ncard = _ by
      rw [area_one, Set.ncard_univ]
      obtain ⟨a, b⟩ := p
      fin_cases a; fin_cases b
      simp [clue]⟩

/-- It rejects the one-cell grid with the number `2`: every connected area has one cell. -/
example : WellFormed ([[2]] : ChocoBananaInstance) ∧
    chocoBananaDec (bitEncode ([[2]] : ChocoBananaInstance)) = false := by
  have hinf : ¬ ChocoBananaFeasible ([[2]] : ChocoBananaInstance) := by
    rintro ⟨black, -, -, hnum⟩
    have h := hnum (⟨0, by decide⟩, ⟨0, by decide⟩) (by decide)
    have hle := Set.ncard_le_card (area black (⟨0, by decide⟩, ⟨0, by decide⟩))
    rw [h] at hle
    simp [clue, cols] at hle
  exact ⟨by unfold WellFormed; decide, by simp [chocoBananaDec, bitDecode_bitEncode, hinf]⟩

/-- It rejects the empty grid: with no cell every painting satisfies the rules, and only the
requirement of a row rejects it. -/
example : ChocoBananaFeasible ([] : ChocoBananaInstance) ∧
    chocoBananaDec (bitEncode ([] : ChocoBananaInstance)) = false := by
  have hw : ¬ WellFormed ([] : ChocoBananaInstance) := fun h => absurd h.1 (by decide)
  exact ⟨⟨fun _ => true, fun p => p.1.elim0, fun p => p.1.elim0, fun p => p.1.elim0⟩, by
    simp [chocoBananaDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: rows of different lengths. -/
example : ¬ WellFormed ([[1, 0], [1]] : ChocoBananaInstance) := by unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : chocoBananaDec [true] = false := by
  have h : bitDecode (α := ChocoBananaInstance) [true] = none := rfl
  simp [chocoBananaDec, h]

end MetaMathlibExt.Complexity.NPComplete.ChocoBanana
