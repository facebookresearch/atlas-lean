/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SpiralGalaxiesDefs

namespace MetaMathlibExt.Complexity.NPComplete.SpiralGalaxies

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : SpiralGalaxiesInstance) :
    spiralGalaxiesDec (bitEncode i) = true ↔ WellFormed i ∧ SpiralGalaxiesFeasible i := by
  simp [spiralGalaxiesDec, bitDecode_bitEncode]

/-- A one-cell board with its centre in the middle of the cell. -/
private abbrev one : SpiralGalaxiesInstance :=
  [[false, false, false], [false, true, false], [false, false, false]]

/-- The single cell is its own galaxy: it covers the centre, it is symmetric about it, and it is
connected. -/
private theorem one_solution : IsSolution one fun _ => ⟨0, by decide⟩ := by
  intro j
  have hs : Subsingleton (Fin (centres one).length) := inferInstanceAs (Subsingleton (Fin 1))
  have hj : j = ⟨0, by decide⟩ := Subsingleton.elim _ _
  subst hj
  refine ⟨by decide, by decide, ?_⟩
  have : Nonempty {p : Fin (rows one) × Fin (cols one) |
      (fun _ => (⟨0, by decide⟩ : Fin (centres one).length)) p = ⟨0, by decide⟩} :=
    ⟨⟨(⟨0, by decide⟩, ⟨0, by decide⟩), rfl⟩⟩
  exact ⟨fun a b => by
    have : a = b := by
      apply Subtype.ext
      have h1 : Subsingleton (Fin (rows one) × Fin (cols one)) :=
        inferInstanceAs (Subsingleton (Fin 1 × Fin 1))
      exact Subsingleton.elim _ _
    rw [this]⟩

/-- A one-cell board with a centre is solved by its single galaxy. -/
example : spiralGalaxiesDec (bitEncode one) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, _, one_solution⟩

/-- A one-cell board without a centre has no galaxy to put its cell in. -/
example :
    WellFormed [[false, false, false], [false, false, false], [false, false, false]] ∧
      spiralGalaxiesDec
        (bitEncode ([[false, false, false], [false, false, false], [false, false, false]] :
          SpiralGalaxiesInstance)) = false := by
  have hf : ¬ SpiralGalaxiesFeasible
      [[false, false, false], [false, false, false], [false, false, false]] := by
    rintro ⟨g, -⟩
    exact (g (⟨0, by decide⟩, ⟨0, by decide⟩)).elim0
  exact ⟨by unfold WellFormed; decide, by simp [spiralGalaxiesDec, bitDecode_bitEncode, hf]⟩

/-- `centres` lists the marked positions of the half-unit grid, row by row. -/
example : centres [[true, false, false], [false, false, true], [false, false, false]] =
    [(0, 0), (1, 2)] := by decide

/-- A single row is malformed; it has no cell, so it is vacuously solved. -/
example :
    SpiralGalaxiesFeasible [[false]] ∧
      spiralGalaxiesDec (bitEncode ([[false]] : SpiralGalaxiesInstance)) = false := by
  have hw : ¬ WellFormed [[false]] := by unfold WellFormed; decide
  exact ⟨⟨fun p => (p.1.elim0), fun j => j.elim0⟩,
    by simp [spiralGalaxiesDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : spiralGalaxiesDec [true] = false := by
  have h : bitDecode (α := SpiralGalaxiesInstance) [true] = none := rfl
  simp [spiralGalaxiesDec, h]

end MetaMathlibExt.Complexity.NPComplete.SpiralGalaxies
