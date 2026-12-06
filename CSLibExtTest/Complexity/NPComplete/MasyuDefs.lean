/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MasyuDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.Masyu

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : MasyuInstance) :
    masyuDec (bitEncode i) = true ↔ WellFormed i ∧ MasyuFeasible i := by
  simp [masyuDec, bitDecode_bitEncode]

/-- The instance type. -/
private abbrev Inst : Type := MasyuInstance

/-- The grid graph of a `2 × 2` board. -/
private abbrev G2 : SimpleGraph (Fin 2 × Fin 2) :=
  SimpleGraph.pathGraph 2 □ SimpleGraph.pathGraph 2

/-- Cells of a `2 × 2` board sharing a side are adjacent. -/
private theorem adj (x y : Fin 2 × Fin 2)
    (h : (x.1 = y.1 ∧ (x.2 : ℕ) + (y.2 : ℕ) = 1) ∨ (x.2 = y.2 ∧ (x.1 : ℕ) + (y.1 : ℕ) = 1)) :
    G2.Adj x y := by
  rw [SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, SimpleGraph.pathGraph_adj]
  omega

/-- The square loop around a `2 × 2` board. -/
private def square : G2.Walk (0, 0) (0, 0) :=
  .cons (adj (0, 0) (0, 1) (Or.inl ⟨rfl, rfl⟩)) <|
  .cons (adj (0, 1) (1, 1) (Or.inr ⟨rfl, rfl⟩)) <|
  .cons (adj (1, 1) (1, 0) (Or.inl ⟨rfl, rfl⟩)) <|
  .cons (adj (1, 0) (0, 0) (Or.inr ⟨rfl, rfl⟩)) .nil

/-- The square loop is a cycle through all four cells. -/
private theorem square_isCycle : square.IsCycle := by
  rw [SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def]
  exact ⟨by decide, by simp [square], by decide⟩

/-- Every cell lies on the square loop. -/
private theorem mem_square (x : Fin 2 × Fin 2) : x ∈ square.support := by
  fin_cases x <;> decide

/-- A `2 × 2` board whose entries are not pearls is solved by the square loop. -/
private theorem square_solves (a : ℕ) (ha : a ≠ 1 ∧ a ≠ 2) :
    MasyuFeasible ([[a, 0], [0, 0]] : Inst) :=
  ⟨_, square, square_isCycle, fun x _ => mem_square x,
    fun x h => absurd h (by fin_cases x <;> simp [cell, ha.2]),
    fun x h => absurd h (by fin_cases x <;> simp [cell, ha.1])⟩

/-- The empty `2 × 2` board is solved by the square loop: accepted. -/
example : masyuDec (bitEncode ([[0, 0], [0, 0]] : Inst)) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, square_solves 0 (by decide)⟩

/-- A `1 × 1` board has no edges, so no cycle at all. -/
private theorem single_infeasible : ¬ MasyuFeasible ([[0]] : Inst) := by
  rintro ⟨u, _ | @⟨_, v, _, h, _⟩, hc, -⟩
  · exact hc.ne_nil rfl
  · have h₁ : (u.1 : ℕ) < 1 := u.1.2
    have h₂ : (u.2 : ℕ) < 1 := u.2.2
    have h₃ : (v.1 : ℕ) < 1 := v.1.2
    have h₄ : (v.2 : ℕ) < 1 := v.2.2
    rw [SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, SimpleGraph.pathGraph_adj] at h
    omega

/-- The decision problem rejects the well-formed `1 × 1` board. -/
example : WellFormed ([[0]] : Inst) ∧ masyuDec (bitEncode ([[0]] : Inst)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  cases h : masyuDec (bitEncode ([[0]] : Inst))
  · rfl
  · exact absurd ((dec_bitEncode _).1 h).2 single_infeasible

/-- An entry `3` is malformed; it is no pearl, so the square loop still solves the board. -/
example : MasyuFeasible ([[3, 0], [0, 0]] : Inst) ∧ ¬ WellFormed ([[3, 0], [0, 0]] : Inst) :=
  ⟨square_solves 3 (by decide), by unfold WellFormed; decide⟩

/-- A ragged board is malformed. -/
example : ¬ WellFormed ([[0, 0], [0]] : Inst) := by unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : masyuDec [true] = false := by
  have h : bitDecode (α := MasyuInstance) [true] = none := rfl
  simp [masyuDec, h]

end MetaMathlibExt.Complexity.NPComplete.Masyu
