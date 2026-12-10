/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Gadgets.GridLadderStage
public import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Gadgets.XorFamily
public import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Gadgets.Count

/-!
# The exclusive-or gadgets of the grid

After the ladders are eliminated, every literal cell carries the exclusive-or gadget on its
offsets `3, …, 6`, coupling the clause edge `ρ (r, s - 1) → ρ (r, s)` with the edge into the path
vertex of the literal. Literal cells are indexed by `(i, j) ∈ litCells φ V`, clause `i` and slot
`j`, which is grid cell `(i + 1, j + 1)`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Gadgets

open Grid Cslib.Complexity.DenseSAT

variable {R : Type*} [CommRing R]

/-- The grid matrix with its ladders eliminated. -/
def gridInt (φ : CNF) (m V k : ℕ) : Matrix (Vtx m V k) (Vtx m V k) R :=
  ladderFamilyResult (gridMat φ m V k) (gridLv φ) k gridLp gridLq (gridLadders φ m V)

/-- The grid row of clause `i`. -/
def rowOf (m : ℕ) (i : ℕ) : Fin (m + 1) := Fin.ofNat (m + 1) (i + 1)

/-- The grid column of slot `j`. -/
def colOf (V : ℕ) (j : ℕ) : Fin (V + 1) := Fin.ofNat (V + 1) (j + 1)

/-- The path offset of a literal: `1` (true path) for a positive literal, `2` otherwise. -/
def pathOff (b : Option Bool) : Fin 9 := if b = some true then 1 else 2

/-- Vertex `a` of the exclusive-or gadget of literal cell `o`. -/
def xorG {m V k : ℕ} (o : ℕ × ℕ) (a : Fin 4) : Vtx m V k :=
  (rowOf m o.1, colOf V o.2, .inl ⟨3 + a, by omega⟩)

/-- The tail `ρ (i + 1, j)` of the clause edge of literal cell `o = (i, j)`. -/
def xorU {m V k : ℕ} (o : ℕ × ℕ) : Vtx m V k :=
  (rowOf m o.1, Fin.ofNat (V + 1) o.2, .inl 0)

/-- The head `ρ (i + 1, j + 1)` of the clause edge of literal cell `o = (i, j)`. -/
def xorU' {m V k : ℕ} (o : ℕ × ℕ) : Vtx m V k :=
  (rowOf m o.1, colOf V o.2, .inl 0)

/-- The tail of the variable edge of literal cell `o = (i, j)`: the hub of column `j + 1` for
`i = 0`, else the path vertex of the literal in cell `(i, j + 1)`. -/
def xorV (φ : CNF) {m V k : ℕ} (o : ℕ × ℕ) : Vtx m V k :=
  if o.1 = 0 then (0, colOf V o.2, .inl 0)
  else (Fin.ofNat (m + 1) o.1, colOf V o.2, .inl (pathOff (slotAt φ o.1 o.2)))

/-- The head of the variable edge of literal cell `o`: its path vertex in cell `(i + 1, j + 1)`. -/
def xorV' (φ : CNF) {m V k : ℕ} (o : ℕ × ℕ) : Vtx m V k :=
  (rowOf m o.1, colOf V o.2, .inl (pathOff (slotAt φ o.1 o.2)))

/-- **The grid after the exclusive-or stage**: every gadget isolated; the clause edge of each
cell in `T` forced, the variable edge of each other literal cell forced. -/
def gridW (φ : CNF) (m V k : ℕ) (T : Finset (ℕ × ℕ)) : Matrix (Vtx m V k) (Vtx m V k) R :=
  xorFamilyRest (gridInt φ m V k) xorG xorU (xorV φ) xorU' (xorV' φ) (litCells φ V) T

/-- The summand of `sum_choices_eq_satCount`: the number of assignments consistent with the
choice `T` times the indicator that every clause has a literal outside `T`. -/
def choiceTerm (φ : CNF) (V : ℕ) (T : Finset (ℕ × ℕ)) : ℕ :=
  (∏ s ∈ Finset.range V,
    ((if (∀ r < φ.length, slotAt φ r s = some true → (r, s) ∉ T) ∧
        (∀ r < φ.length, slotAt φ r s = some false → (r, s) ∈ T) then 1 else 0) +
      (if (∀ r < φ.length, slotAt φ r s = some true → (r, s) ∈ T) ∧
        (∀ r < φ.length, slotAt φ r s = some false → (r, s) ∉ T) then 1 else 0))) *
  ∏ r ∈ Finset.range φ.length, (if ∃ s < V, (slotAt φ r s).isSome ∧ (r, s) ∉ T then 1 else 0)

theorem sum_choiceTerm (φ : CNF) (V : ℕ) (hV : ∀ c ∈ φ, c.length = V) :
    ∑ T ∈ (litCells φ V).powerset, choiceTerm φ V T = satCount V φ :=
  sum_choices_eq_satCount φ V hV

end MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Gadgets
