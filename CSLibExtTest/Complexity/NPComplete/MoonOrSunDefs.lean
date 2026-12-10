/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MoonOrSunDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.MoonOrSun

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : MoonOrSunInstance) :
    moonOrSunDec (bitEncode i) = true ↔ WellFormed i ∧ MoonOrSunFeasible i := by
  simp [moonOrSunDec, bitDecode_bitEncode]

/-- The instance type. -/
private abbrev Inst : Type := MoonOrSunInstance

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

/-- The square loop starts at the first cell. -/
private theorem zero_mem : ((0, 0) : Fin 2 × Fin 2) ∈ square.support := by decide

/-- A `1 × 1` grid has no edges, so no cycle at all. -/
private theorem no_cycle_1x1 {m n : ℕ} (hm : m = 1) (hn : n = 1) (u : Fin m × Fin n)
    (c : (SimpleGraph.pathGraph m □ SimpleGraph.pathGraph n).Walk u u) : ¬ c.IsCycle := by
  subst hm hn
  intro hc
  cases c with
  | nil => exact hc.ne_nil rfl
  | cons h _ =>
    rw [SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, SimpleGraph.pathGraph_adj] at h
    omega

/-- The induced graph on all cells of a connected grid is connected. -/
private theorem connected_univ {V : Type*} (G : SimpleGraph V) (s : Set V) (hs : ∀ x, x ∈ s)
    (hG : G.Connected) : (G.induce s).Connected := by
  rw [Set.eq_univ_of_forall hs]
  exact (SimpleGraph.induceUnivIso _).connected_iff.2 hG

/-- The `2 × 2` grid is connected. -/
private theorem g2_connected : G2.Connected :=
  (SimpleGraph.connected_pathGraph_add_one 1).boxProd (SimpleGraph.connected_pathGraph_add_one 1)

/-- One room `0` filling a `2 × 2` board, the first cell marked `a`. -/
private abbrev board (a : ℕ) : Inst := (1, [[(0, a), (0, 0)], [(0, 0), (0, 0)]])

/-- Every cell of the board lies in room `0`. -/
private theorem room_zero (a : ℕ) (x : Fin 2 × Fin 2) : (cell (board a) x).1 = 0 := by
  fin_cases x <;> rfl

/-- The square loop and any room types solve a one-room `2 × 2` board without moons or suns. -/
private theorem board_feasible (a : ℕ) (ha : a ≠ 1 ∧ a ≠ 2) : MoonOrSunFeasible (board a) := by
  have hmark : ∀ x : Fin 2 × Fin 2, (cell (board a) x).2 = a ∨ (cell (board a) x).2 = 0 := by
    intro x; fin_cases x <;> simp [cell]
  refine ⟨_, square, square_isCycle, fun _ => true, fun k hk => ⟨((0, 0) : Fin 2 × Fin 2),
    zero_mem, by rw [room_zero a ((0, 0) : Fin 2 × Fin 2)]; simp at hk; omega⟩,
    fun k _ => ?_, fun x hx => ?_, fun x hx => ?_,
    fun d _ h => absurd ((room_zero a d.fst).trans (room_zero a d.snd).symm) h⟩
  · refine (List.length_eq_zero_iff.2 (List.filter_eq_nil_iff.2 fun d _ => ?_)).trans_le
      (Nat.zero_le 1)
    simp [room_zero a d.fst, room_zero a d.snd]
  · rcases hmark x with h | h <;> omega
  · rcases hmark x with h | h <;> omega

/-- The one-room board without marks is well formed. -/
private theorem board_wellFormed : WellFormed (board 0) :=
  ⟨by decide, by decide, by decide, by decide, fun k hk => by
    obtain rfl : k = 0 := by simpa using hk
    exact connected_univ _ _ (room_zero 0) g2_connected⟩

/-- The one-room `2 × 2` board is solved by the square loop: accepted. -/
example : moonOrSunDec (bitEncode (board 0)) = true :=
  (dec_bitEncode _).2 ⟨board_wellFormed, board_feasible 0 (by decide)⟩

/-- A `1 × 1` board has no cycle, so it is unsolvable. -/
private theorem single_infeasible : ¬ MoonOrSunFeasible ((1, [[(0, 0)]]) : Inst) :=
  fun ⟨u, c, hc, _⟩ => no_cycle_1x1 rfl rfl u c hc

/-- The decision problem rejects the well-formed `1 × 1` board. -/
example : WellFormed ((1, [[(0, 0)]]) : Inst) ∧
    moonOrSunDec (bitEncode ((1, [[(0, 0)]]) : Inst)) = false := by
  refine ⟨⟨by decide, by decide, by decide, by decide, fun k hk => ?_⟩, ?_⟩
  · obtain rfl : k = 0 := by simpa using hk
    refine connected_univ _ _ (fun x => ?_) ((SimpleGraph.connected_pathGraph_add_one 0).boxProd
      (SimpleGraph.connected_pathGraph_add_one 0))
    obtain ⟨⟨r, hr⟩, ⟨c, hc⟩⟩ := x
    change r < 1 at hr
    change c < 1 at hc
    obtain rfl : r = 0 := by omega
    obtain rfl : c = 0 := by omega
    rfl
  · cases h : moonOrSunDec (bitEncode ((1, [[(0, 0)]]) : Inst))
    · rfl
    · exact absurd ((dec_bitEncode _).1 h).2 single_infeasible

/-- A mark `3` is malformed; it is neither a moon nor a sun, so the square loop still solves the
board. -/
example : MoonOrSunFeasible (board 3) ∧ ¬ WellFormed (board 3) :=
  ⟨board_feasible 3 (by decide), fun h => absurd h.2.2.2.1 (by decide)⟩

/-- Every room must be a nonempty set of cells: room `1` of two rooms is empty. -/
example : ¬ WellFormed ((2, [[(0, 0)]]) : Inst) := fun h => by
  obtain ⟨⟨⟨⟨r, hr⟩, ⟨c, hc⟩⟩, hx⟩⟩ := (h.2.2.2.2 1 (by decide)).nonempty
  change r < 1 at hr
  change c < 1 at hc
  obtain rfl : r = 0 := by omega
  obtain rfl : c = 0 := by omega
  simp [cell] at hx

/-- A lone continuation bit is a truncated instance encoding. -/
example : moonOrSunDec [true] = false := by
  have h : bitDecode (α := MoonOrSunInstance) [true] = none := rfl
  simp [moonOrSunDec, h]

end MetaMathlibExt.Complexity.NPComplete.MoonOrSun
