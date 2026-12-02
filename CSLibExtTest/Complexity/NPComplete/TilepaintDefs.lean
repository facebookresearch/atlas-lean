/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TilepaintDefs
import Mathlib.Algebra.BigOperators.Fin

namespace MetaMathlibExt.Complexity.NPComplete.Tilepaint

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts the encoding of an instance exactly when the instance is well
formed and feasible. -/
example (i : TilepaintInstance) :
    tilepaintDec (bitEncode i) = true ↔ WellFormed i ∧ TilepaintFeasible i := by
  simp [tilepaintDec, bitDecode_bitEncode]

private theorem rejects_undecodable (bits : List Bool)
    (h : bitDecode (α := TilepaintInstance) bits = none) :
    tilepaintDec bits = false := by
  simp [tilepaintDec, h]

/-- A lone continuation bit is a truncated instance encoding. -/
example : tilepaintDec [true] = false :=
  rejects_undecodable [true] rfl

private theorem rejects_malformed (i : TilepaintInstance) (h : ¬ WellFormed i) :
    tilepaintDec (bitEncode i) = false := by
  simp [tilepaintDec, bitDecode_bitEncode, h]

/-- A ragged grid, whose second row is longer than its first, is malformed: `tile` reads every
row only up to the first row's length, so only the row-length condition rejects it. -/
private theorem ragged_not_wellFormed : ¬ WellFormed ([[0], [0, 0]], [0, 0], [0]) := by
  intro h
  exact absurd (h.2.2.1 [0, 0] (by simp)) (by decide)

example : tilepaintDec (bitEncode (([[0], [0, 0]], [0, 0], [0]) : TilepaintInstance)) = false :=
  rejects_malformed _ ragged_not_wellFormed

/-- Tile `0` occupies the two end cells of a one-row grid, separated by tile `1`, so it is not
connected and the instance is malformed. -/
private theorem disconnected_not_wellFormed : ¬ WellFormed ([[0, 1, 0]], [0], [0, 0, 0]) := by
  rintro ⟨-, -, -, -, -, hconn⟩
  have hbot : tileGraph (([[0, 1, 0]], [0], [0, 0, 0]) : TilepaintInstance) = ⊥ := by
    ext p q
    simp only [SimpleGraph.bot_adj, iff_false]
    revert p q
    simp only [tileGraph, grid, SimpleGraph.inf_adj, SimpleGraph.boxProd_adj,
      SimpleGraph.pathGraph_adj, SimpleGraph.fromRel_adj]
    decide
  have h := hconn ((0 : Fin 1), (0 : Fin 3)) ((0 : Fin 1), (2 : Fin 3)) rfl
  rw [hbot, SimpleGraph.reachable_bot] at h
  exact absurd h (by decide)

example :
    tilepaintDec (bitEncode (([[0, 1, 0]], [0], [0, 0, 0]) : TilepaintInstance)) = false :=
  rejects_malformed _ disconnected_not_wellFormed

/-- Painting tile `0` black gives one black cell in the row and in the first column. -/
example : TilepaintFeasible ([[0, 1]], [1], [1, 0]) := by
  refine ⟨fun p => decide (p.2.val = 0), ?_, ?_, ?_⟩ <;> decide

/-- A one-row grid filled by a single tile of two cells is well formed. -/
example : WellFormed ([[0, 0]], [1], [1, 0]) := by
  refine ⟨by decide, by decide, by decide, rfl, rfl, ?_⟩
  have hadj : (tileGraph (([[0, 0]], [1], [1, 0]) : TilepaintInstance)).Adj
      (⟨0, by decide⟩, ⟨0, by decide⟩) (⟨0, by decide⟩, ⟨1, by decide⟩) := by
    simp only [tileGraph, grid, SimpleGraph.inf_adj, SimpleGraph.boxProd_adj,
      SimpleGraph.pathGraph_adj, SimpleGraph.fromRel_adj]
    decide
  intro p q _
  change Fin 1 × Fin 2 at p q
  fin_cases p <;> fin_cases q
  · exact .refl _
  · exact hadj.reachable
  · exact hadj.symm.reachable
  · exact .refl _

/-- With a single tile of two cells, the row has 0 or 2 black cells, never the required 1. -/
example : ¬ TilepaintFeasible ([[0, 0]], [1], [1, 0]) := by
  rintro ⟨black, htile, hrow, -⟩
  have h : black ((0 : Fin 1), (0 : Fin 2)) = black ((0 : Fin 1), (1 : Fin 2)) :=
    htile _ _ rfl
  have hr : (Finset.univ.filter fun c : Fin 2 => black ((0 : Fin 1), c) = true).card = 1 :=
    hrow (0 : Fin 1)
  rw [Finset.card_filter, Fin.sum_univ_two, ← h] at hr
  cases hb : black ((0 : Fin 1), (0 : Fin 2)) <;> simp [hb] at hr

end MetaMathlibExt.Complexity.NPComplete.Tilepaint
