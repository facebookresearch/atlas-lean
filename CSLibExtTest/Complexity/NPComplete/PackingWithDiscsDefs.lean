/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PackingWithDiscsDefs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace MetaMathlibExt.Complexity.NPComplete.PackingWithDiscs

open PackingSquaresRectilinearPolygon
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : PackingSquaresRectilinearPolygonInstance) :
    packingWithDiscsDec (bitEncode i) = true ↔ WellFormed i ∧ PackingWithDiscsFeasible i := by
  simp [packingWithDiscsDec, bitDecode_bitEncode]

/-- The one-cell polygon with discs of diameter `d` and the bound `K`. -/
private abbrev cell1 (d K : ℕ) : PackingSquaresRectilinearPolygonInstance := (d, [(0, 0)], K)

/-- A point lies in the one-cell polygon exactly when it is in `[0, 1]²`. -/
private theorem inPolygon_cell1 (d K : ℕ) (p : ℝ × ℝ) :
    InPolygon (cell1 d K) p ↔ 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 := by
  simp [InPolygon]

/-- The one-cell polygon is a polyomino. -/
private theorem cell1_wellFormed (K : ℕ) (hK : 0 < K) : WellFormed (cell1 1 K) := by
  refine ⟨Nat.one_pos, List.nodup_singleton _, ⟨by simp [PolyominoPacking.pieceCells],
    fun x hx y hy => ?_⟩, hK⟩
  simp only [PolyominoPacking.pieceCells, List.map_cons, List.map_nil, List.toFinset_cons,
    List.toFinset_nil, insert_empty_eq, Finset.mem_singleton] at hx hy
  subst hx hy
  exact .refl

/-- The disc of diameter `1` centered at `(1/2, 1/2)` lies in the unit cell. -/
private theorem one_feasible : PackingWithDiscsFeasible (cell1 1 1) := by
  refine ⟨fun _ => (1 / 2, 1 / 2), fun j p hp => ?_, fun j j' h => ?_⟩
  · rw [inPolygon_cell1]
    simp only [Nat.cast_one] at hp
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (p.1 - 1 / 2), sq_nonneg (p.2 - 1 / 2)]
  · have : ∀ a b : Fin (cell1 1 1).2.2, a = b := by decide
    exact absurd (this j j') h

/-- A disc of diameter `1` in the unit cell is centered at `(1/2, 1/2)`. -/
private theorem center_eq (K : ℕ) (c : ℝ × ℝ)
    (h : ∀ p : ℝ × ℝ, (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2 ≤ (((cell1 1 K).1 : ℝ) / 2) ^ 2 →
      InPolygon (cell1 1 K) p) : c = (1 / 2, 1 / 2) := by
  have l := (inPolygon_cell1 1 K _).mp (h (c.1 - 1 / 2, c.2) (by norm_num))
  have r := (inPolygon_cell1 1 K _).mp (h (c.1 + 1 / 2, c.2) (by norm_num))
  have d := (inPolygon_cell1 1 K _).mp (h (c.1, c.2 - 1 / 2) (by norm_num))
  have u := (inPolygon_cell1 1 K _).mp (h (c.1, c.2 + 1 / 2) (by norm_num))
  obtain ⟨a, b⟩ := c
  simp only at l r d u
  ext <;> simp <;> linarith [l.1, r.2.1, d.2.2.1, u.2.2.2]

/-- Both discs of diameter `1` would be centered at `(1/2, 1/2)`, at distance `0 < 1`. -/
private theorem two_infeasible : ¬ PackingWithDiscsFeasible (cell1 1 2) := by
  rintro ⟨c, hin, hsep⟩
  have h0 := center_eq 2 (c 0) (hin 0)
  have h1 := center_eq 2 (c 1) (hin 1)
  have := hsep 0 1 (by decide)
  rw [h0, h1] at this
  norm_num at this

/-- The decision problem accepts the encoding of `cell1 1 1`. -/
example : packingWithDiscsDec (bitEncode (cell1 1 1)) = true := by
  simp [packingWithDiscsDec, bitDecode_bitEncode, cell1_wellFormed 1 (by decide), one_feasible]

/-- It rejects the encoding of the well-formed instance `cell1 1 2`. -/
example : WellFormed (cell1 1 2) ∧ packingWithDiscsDec (bitEncode (cell1 1 2)) = false :=
  ⟨cell1_wellFormed 2 (by decide), by
    simp [packingWithDiscsDec, bitDecode_bitEncode, two_infeasible]⟩

/-- Malformed: diameter `0`. Discs are points, which need no separation, so the feasibility
predicate alone accepts two of them at one point. -/
example : PackingWithDiscsFeasible (cell1 0 2) ∧ ¬ WellFormed (cell1 0 2) ∧
    packingWithDiscsDec (bitEncode (cell1 0 2)) = false := by
  have hw : ¬ WellFormed (cell1 0 2) := fun h => absurd h.1 (by decide)
  refine ⟨⟨fun _ => (0, 0), fun j p hp => ?_, fun j j' _ => by simp⟩, hw, ?_⟩
  · rw [inPolygon_cell1]
    simp only [Nat.cast_zero, zero_div] at hp
    have h1 : p.1 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
    have h2 : p.2 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
    simp [h1, h2]
  · simp [packingWithDiscsDec, bitDecode_bitEncode, hw]

/-- A lone continuation bit is a truncated instance encoding. -/
example : packingWithDiscsDec [true] = false := by
  have h : bitDecode (α := PackingSquaresRectilinearPolygonInstance) [true] = none := rfl
  simp [packingWithDiscsDec, h]

end MetaMathlibExt.Complexity.NPComplete.PackingWithDiscs
