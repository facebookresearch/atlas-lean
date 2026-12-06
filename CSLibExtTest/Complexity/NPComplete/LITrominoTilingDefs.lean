/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.LITrominoTilingDefs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace MetaMathlibExt.Complexity.NPComplete.LITrominoTiling

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : LITrominoTilingInstance) :
    liTrominoTilingDec (bitEncode i) = true ↔ WellFormed i ∧ LITrominoTilingFeasible i := by
  simp [liTrominoTilingDec, bitDecode_bitEncode]

/-- Short name for the instance type. -/
private abbrev Inst : Type := LITrominoTilingInstance

/-- Adjacency of cells: one coordinate equal and the other differing by one. -/
private theorem cell_adj (a b : ℕ × ℕ) :
    CellGraph.Adj a b ↔ (a.2 = b.2 ∧ (a.1 + 1 = b.1 ∨ b.1 + 1 = a.1)) ∨
      (a.1 = b.1 ∧ (a.2 + 1 = b.2 ∨ b.2 + 1 = a.2)) := by
  simp only [CellGraph, SimpleGraph.boxProd_adj, SimpleGraph.hasse_adj, Nat.covBy_iff_add_one_eq]
  tauto

/-- A row of three cells. -/
private abbrev bar : LITrominoTilingInstance := [(0, 0), (1, 0), (2, 0)]

/-- A row of two cells. -/
private abbrev pair : LITrominoTilingInstance := [(0, 0), (1, 0)]

/-- The cells of a row `(0, 0), …, (n, 0)` are connected: each is reached from `(0, 0)` along the
row. -/
private theorem row_connected (l : Inst) (hl : l ≠ [])
    (hrow : ∀ x ∈ l, x.2 = 0 ∧ ∀ k ≤ x.1, (k, 0) ∈ l) :
    (CellGraph.induce {x | x ∈ l}).Connected := by
  have h0 : ((0 : ℕ), (0 : ℕ)) ∈ l := by
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil l hl
    exact (hrow x hx).2 0 (Nat.zero_le _)
  have key : ∀ k, (k, 0) ∈ l → ∀ hk : (k, 0) ∈ l,
      (CellGraph.induce {x | x ∈ l}).Reachable ⟨(0, 0), h0⟩ ⟨(k, 0), hk⟩ := by
    intro k
    induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro hk _
      have hk' : (k, 0) ∈ l := (hrow _ hk).2 k (Nat.le_succ k)
      refine (ih hk' hk').trans (SimpleGraph.Adj.reachable ?_)
      show CellGraph.Adj (k, 0) (k + 1, 0)
      rw [cell_adj]
      omega
  have : Nonempty {x | x ∈ l} := ⟨⟨_, h0⟩⟩
  refine SimpleGraph.Connected.mk fun a b => ?_
  obtain ⟨⟨a1, a2⟩, ha⟩ := a
  obtain ⟨⟨b1, b2⟩, hb⟩ := b
  obtain rfl := (hrow _ ha).1
  obtain rfl := (hrow _ hb).1
  exact (key a1 ha ha).symm.trans (key b1 hb hb)

/-- `bar` is well formed. -/
private theorem bar_wellFormed : WellFormed bar :=
  ⟨by decide, by decide, row_connected _ (by decide) (by decide)⟩

/-- One horizontal I-tromino covers `bar`. -/
private theorem bar_feasible : LITrominoTilingFeasible bar :=
  ⟨[], [(false, (0, 0))], by decide⟩

/-- The decision problem accepts `bar`. -/
example : liTrominoTilingDec (bitEncode bar) = true :=
  (dec_bitEncode _).2 ⟨bar_wellFormed, bar_feasible⟩

/-- An L-tromino in rotation `0` covers its `2 × 2` block without the block's first cell; a
vertical I-tromino covers three cells of a column. -/
example : RightTrominoTiling.trominoCells 0 (0, 0) = [(1, 0), (0, 1), (1, 1)] ∧
    barCells true (0, 0) = [(0, 0), (0, 1), (0, 2)] := by decide

/-- Every placed tromino covers three cells. -/
private theorem tiling_length (ls : List (Fin 4 × (ℕ × ℕ))) (bs : List (Bool × (ℕ × ℕ))) :
    ((ls.flatMap fun t => RightTrominoTiling.trominoCells t.1 t.2) ++
      bs.flatMap fun t => barCells t.1 t.2).length = 3 * ls.length + 3 * bs.length := by
  have hl : ∀ t : Fin 4 × (ℕ × ℕ), (RightTrominoTiling.trominoCells t.1 t.2).length = 3 := by
    rintro ⟨o, p⟩
    simp only [RightTrominoTiling.trominoCells, RightTrominoTiling.blockCells]
    fin_cases o <;> rfl
  have hb : ∀ t : Bool × (ℕ × ℕ), (barCells t.1 t.2).length = 3 := by
    rintro ⟨v, p⟩
    cases v <;> rfl
  simp only [List.length_append, List.length_flatMap, hl, hb, List.map_const', List.sum_replicate,
    smul_eq_mul]
  ring

/-- Two cells cannot be split into trominoes of three cells each. -/
private theorem pair_infeasible : ¬ LITrominoTilingFeasible pair := by
  rintro ⟨ls, bs, h⟩
  have := h.length_eq
  rw [tiling_length] at this
  simp at this
  omega

/-- It rejects the well-formed instance `pair`. -/
example : WellFormed pair ∧ liTrominoTilingDec (bitEncode pair) = false :=
  ⟨⟨by decide, by decide, row_connected _ (by decide) (by decide)⟩,
    by simp [liTrominoTilingDec, bitDecode_bitEncode, pair_infeasible]⟩

/-- The empty polygon is malformed, although the empty tiling covers it. -/
example : LITrominoTilingFeasible [] ∧ liTrominoTilingDec (bitEncode ([] : Inst)) = false := by
  have hw : ¬ WellFormed ([] : Inst) := fun h => h.1 rfl
  exact ⟨⟨[], [], by decide⟩, by simp [liTrominoTilingDec, bitDecode_bitEncode, hw]⟩

/-- Two rows of three cells, five rows apart. -/
private abbrev apart : LITrominoTilingInstance := [(0, 0), (1, 0), (2, 0), (0, 5), (1, 5), (2, 5)]

/-- Two I-trominoes tile `apart`, but no edge joins its two rows, so it is not connected and is
malformed. -/
example : LITrominoTilingFeasible apart ∧ ¬ WellFormed apart := by
  refine ⟨⟨[], [(false, (0, 0)), (false, (0, 5))], by decide⟩, fun h => ?_⟩
  obtain ⟨p⟩ := h.2.2.preconnected ⟨(0, 0), by decide⟩ ⟨(0, 5), by decide⟩
  obtain ⟨d, -, h1, h2⟩ := p.exists_boundary_dart {x | x.1.2 = 0} rfl (by simp)
  have hadj : CellGraph.Adj d.fst.1 d.snd.1 := d.adj
  have hrows : ∀ x ∈ apart, x.2 = 0 ∨ x.2 = 5 := by decide
  have h3 := hrows _ d.snd.2
  rw [cell_adj] at hadj
  simp only [Set.mem_ofPred_eq] at h1 h2
  omega

/-- A cell listed twice is malformed. -/
example : ¬ WellFormed ([(0, 0), (0, 0), (1, 0)] : Inst) := fun h => absurd h.2.1 (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : liTrominoTilingDec [true] = false := by
  have h : bitDecode (α := LITrominoTilingInstance) [true] = none := rfl
  simp [liTrominoTilingDec, h]

end MetaMathlibExt.Complexity.NPComplete.LITrominoTiling
