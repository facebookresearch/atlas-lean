/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OptimalTileSalvageDefs

namespace MetaMathlibExt.Complexity.NPComplete.OptimalTileSalvage

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when the decided proposition holds. -/
private theorem dec_bitEncode (x y : ℕ) (i : OptimalTileSalvageInstance) :
    optimalTileSalvageDec x y (bitEncode i) = true ↔
      WellFormed i ∧ OptimalTileSalvageFeasible x y i := by
  simp [optimalTileSalvageDec, bitDecode_bitEncode]

/-- Short name for the instance type. -/
private abbrev Inst : Type := OptimalTileSalvageInstance

/-- The lower-left cell of a placed rectangle with positive sides is one of its cells. -/
private theorem corner_mem (x y : ℕ) (hx : 0 < x) (hy : 0 < y) (p : (ℕ × ℕ) × Bool) :
    p.1 ∈ placedCells x y p := by
  unfold placedCells rectCells
  split_ifs <;> simp [Set.mem_prod] <;> omega

/-- One cell, one `1 × 1` tile. -/
private abbrev yes : OptimalTileSalvageInstance := ([(0, 0)], 1)

/-- One cell, two `1 × 1` tiles. -/
private abbrev no : OptimalTileSalvageInstance := ([(0, 0)], 2)

/-- A `1 × 1` tile at `c` covers exactly `c`. -/
private theorem unit_cells (c : ℕ × ℕ) (o : Bool) : placedCells 1 1 (c, o) = {c} := by
  ext r
  obtain ⟨r1, r2⟩ := r
  obtain ⟨c1, c2⟩ := c
  cases o <;> simp [placedCells, rectCells, Set.mem_prod, Prod.ext_iff] <;> omega

/-- The tile on the single cell salvages it. -/
private theorem yes_feasible : OptimalTileSalvageFeasible 1 1 yes :=
  ⟨fun _ => ((0, 0), true), fun j r hr => by simp_all [unit_cells],
    fun j j' h => absurd (Subsingleton.elim j j') h⟩

/-- The decision problem for `1 × 1` tiles accepts `yes`. -/
example : optimalTileSalvageDec 1 1 (bitEncode yes) = true :=
  (dec_bitEncode _ _ _).2 ⟨by unfold WellFormed; decide, yes_feasible⟩

/-- Both tiles would cover the single cell, so they overlap. -/
private theorem no_infeasible : ¬ OptimalTileSalvageFeasible 1 1 no := by
  rintro ⟨p, hin, hdis⟩
  have h0 := hin 0 _ (corner_mem 1 1 one_pos one_pos (p 0))
  have h1 := hin 1 _ (corner_mem 1 1 one_pos one_pos (p 1))
  simp only [List.mem_singleton] at h0 h1
  have := hdis 0 1 (by decide)
  rw [Set.disjoint_left] at this
  exact this (corner_mem 1 1 one_pos one_pos (p 0)) (h0 ▸ h1 ▸ corner_mem 1 1 one_pos one_pos (p 1))

/-- It rejects the well-formed instance `no`. -/
example : WellFormed no ∧ optimalTileSalvageDec 1 1 (bitEncode no) = false :=
  ⟨by unfold WellFormed; decide,
    by simp [optimalTileSalvageDec, bitDecode_bitEncode, no_infeasible]⟩

/-- Orientation `false` swaps the sides: a `1 × 2` tile placed with `false` lies flat, two cells
wide and one high, and fits the horizontal domino `(0, 0), (1, 0)`. -/
example : optimalTileSalvageDec 1 2 (bitEncode (([(0, 0), (1, 0)], 1) : Inst)) = true := by
  refine (dec_bitEncode _ _ _).2 ⟨by unfold WellFormed; decide, fun _ => ((0, 0), false),
    fun j r hr => ?_, fun j j' h => absurd (Subsingleton.elim j j') h⟩
  obtain ⟨r1, r2⟩ := r
  simp only [placedCells, rectCells, Bool.false_eq_true, ↓reduceIte, Set.mem_prod,
    Set.mem_Ico] at hr
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
  omega

/-- The bound `0` is malformed, although no tiles always fit. -/
example : OptimalTileSalvageFeasible 1 1 (([(0, 0)], 0) : Inst) ∧
    ¬ WellFormed (([(0, 0)], 0) : Inst) :=
  ⟨⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩, by unfold WellFormed; decide⟩

/-- A cell listed twice is malformed. -/
example : ¬ WellFormed (([(0, 0), (0, 0)], 1) : Inst) := by unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example (x y : ℕ) : optimalTileSalvageDec x y [true] = false := by
  have h : bitDecode (α := OptimalTileSalvageInstance) [true] = none := rfl
  simp [optimalTileSalvageDec, h]

end MetaMathlibExt.Complexity.NPComplete.OptimalTileSalvage
