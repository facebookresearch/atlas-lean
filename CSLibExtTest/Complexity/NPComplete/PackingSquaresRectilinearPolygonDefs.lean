/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PackingSquaresRectilinearPolygonDefs

namespace MetaMathlibExt.Complexity.NPComplete.PackingSquaresRectilinearPolygon

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : PackingSquaresRectilinearPolygonInstance) :
    packingSquaresRectilinearPolygonDec (bitEncode i) = true ↔
      WellFormed i ∧ PackingSquaresRectilinearPolygonFeasible i := by
  simp [packingSquaresRectilinearPolygonDec, bitDecode_bitEncode]

/-- The one-cell polygon with squares of side `d` and the bound `K`. -/
private abbrev cell1 (d K : ℕ) : PackingSquaresRectilinearPolygonInstance := (d, [(0, 0)], K)

/-- A unit square at `c` covers exactly the cell `c`. -/
private theorem mem_unit (c r : ℕ × ℕ) :
    r ∈ Set.Ico c.1 (c.1 + 1) ×ˢ Set.Ico c.2 (c.2 + 1) ↔ r = c := by
  obtain ⟨a, b⟩ := c
  obtain ⟨x, y⟩ := r
  simp only [Set.mem_prod, Set.mem_Ico, Prod.mk.injEq]
  omega

/-- The one-cell polygon is a polyomino. -/
private theorem cell1_wellFormed (K : ℕ) (hK : 0 < K) : WellFormed (cell1 1 K) := by
  refine ⟨Nat.one_pos, List.nodup_singleton _, ⟨by simp [PolyominoPacking.pieceCells],
    fun x hx y hy => ?_⟩, hK⟩
  simp only [PolyominoPacking.pieceCells, List.map_cons, List.map_nil, List.toFinset_cons,
    List.toFinset_nil, insert_empty_eq, Finset.mem_singleton] at hx hy
  subst hx hy
  exact .refl

/-- One unit square fits in the one-cell polygon. -/
private theorem one_feasible : PackingSquaresRectilinearPolygonFeasible (cell1 1 1) := by
  refine ⟨fun _ => (0, 0), fun j r hr => ?_, fun j j' h => ?_⟩
  · rw [mem_unit] at hr
    simp [hr]
  · have : ∀ a b : Fin (cell1 1 1).2.2, a = b := by decide
    exact absurd (this j j') h

/-- Each unit square must sit on the one cell, so two of them overlap. -/
private theorem two_infeasible : ¬ PackingSquaresRectilinearPolygonFeasible (cell1 1 2) := by
  rintro ⟨c, hin, hdisj⟩
  have hc : ∀ j, c j = (0, 0) := fun j => by
    simpa using hin j (c j) ((mem_unit (c j) (c j)).mpr rfl)
  have h01 := hdisj 0 1 (by decide)
  have m0 := (mem_unit (c 0) (0, 0)).mpr (hc 0).symm
  have m1 := (mem_unit (c 1) (0, 0)).mpr (hc 1).symm
  exact Set.disjoint_left.mp h01 m0 m1

/-- The decision problem accepts the encoding of `cell1 1 1`. -/
example : packingSquaresRectilinearPolygonDec (bitEncode (cell1 1 1)) = true := by
  simp [packingSquaresRectilinearPolygonDec, bitDecode_bitEncode, cell1_wellFormed 1 (by decide),
    one_feasible]

/-- It rejects the encoding of the well-formed instance `cell1 1 2`. -/
example : WellFormed (cell1 1 2) ∧
    packingSquaresRectilinearPolygonDec (bitEncode (cell1 1 2)) = false :=
  ⟨cell1_wellFormed 2 (by decide), by
    simp [packingSquaresRectilinearPolygonDec, bitDecode_bitEncode, two_infeasible]⟩

/-- Malformed: side `d = 0`. Empty squares fit anywhere, so the feasibility predicate alone
accepts any `K`. -/
example : PackingSquaresRectilinearPolygonFeasible (cell1 0 5) ∧ ¬ WellFormed (cell1 0 5) ∧
    packingSquaresRectilinearPolygonDec (bitEncode (cell1 0 5)) = false := by
  have hw : ¬ WellFormed (cell1 0 5) := fun h => absurd h.1 (by decide)
  refine ⟨⟨fun _ => (0, 0), fun j r hr => ?_, fun j j' _ => ?_⟩, hw, ?_⟩
  · simp at hr
  · simp
  · simp [packingSquaresRectilinearPolygonDec, bitDecode_bitEncode, hw]

/-- Malformed: a cell listed twice, and `K = 0`. -/
example : ¬ WellFormed ((1, [(0, 0), (0, 0)], 1) : PackingSquaresRectilinearPolygonInstance) ∧
    ¬ WellFormed (cell1 1 0) :=
  ⟨fun h => absurd h.2.1 (by decide), fun h => absurd h.2.2.2 (by decide)⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : packingSquaresRectilinearPolygonDec [true] = false := by
  have h : bitDecode (α := PackingSquaresRectilinearPolygonInstance) [true] = none := rfl
  simp [packingSquaresRectilinearPolygonDec, h]

end MetaMathlibExt.Complexity.NPComplete.PackingSquaresRectilinearPolygon
