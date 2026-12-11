/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ClosestVectorDefs
import Mathlib.Tactic.Linarith

namespace MetaMathlibExt.Complexity.NPComplete.ClosestVector

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The basis `2 e₀, 2 e₁` of the plane, the target `(1, 1)` and the bound `K`. -/
private abbrev evenLattice (K : ℕ) : ClosestVectorInstance :=
  ([[(2, 0), (0, 0)], [(0, 0), (2, 0)]], [(1, 0), (1, 0)], K)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : ClosestVectorInstance) :
    closestVectorDec (bitEncode i) = true ↔ WellFormed i ∧ ClosestVectorFeasible i := by
  simp [closestVectorDec, bitDecode_bitEncode]

/-- An integer is a pair `(positive part, negative part)`, and a missing entry reads as `0`. -/
example : intOf (0, 3) = -3 ∧ intOf (5, 2) = 3 ∧
    basisMatrix (evenLattice 2) ⟨0, by decide⟩ ⟨1, by decide⟩ = 0 ∧
    target ([[(1, 0)]], [], 1) ⟨0, by decide⟩ = 0 := by
  decide

/-- The rows of the even lattice. -/
private abbrev evenRows : List (List (ℕ × ℕ)) := [[(2, 0), (0, 0)], [(0, 0), (2, 0)]]

/-- The basis matrix of the even lattice, indexed by `Fin 2`. -/
private abbrev evenMatrix : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun a j => intOf ((evenRows.getD a []).getD j (0, 0))

/-- The target `(1, 1)`, indexed by `Fin 2`. -/
private abbrev evenTarget : Fin 2 → ℤ :=
  fun j => intOf (([(1, 0), (1, 0)] : List (ℕ × ℕ)).getD j (0, 0))

/-- The even lattice has determinant `4`, so it is a basis. -/
private theorem evenLattice_det (K : ℕ) : (basisMatrix (evenLattice K)).det = 4 := by
  change evenMatrix.det = 4
  rw [Matrix.det_fin_two]
  decide

/-- The lattice point `(2, 2)` is at squared distance `2` from `(1, 1)`, within bound `2`. -/
private theorem evenLattice2_feasible : ClosestVectorFeasible (evenLattice 2) :=
  ⟨fun _ => 1, by decide⟩

/-- The decision problem accepts the even lattice with bound `2`. -/
example : closestVectorDec (bitEncode (evenLattice 2)) = true := by
  have hw : WellFormed (evenLattice 2) :=
    ⟨by decide, by rw [evenLattice_det]; decide, rfl, by decide⟩
  simp [closestVectorDec, bitDecode_bitEncode, hw, evenLattice2_feasible]

/-- Each coordinate of a lattice point is even, hence at distance at least `1` from `1`. -/
private theorem even_far (x : Fin 2 → ℤ) :
    2 ≤ ∑ j, (Matrix.vecMul x evenMatrix j - evenTarget j) ^ 2 := by
  simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, intOf]
  have odd (a : ℤ) : 1 ≤ (a * 2 - 1) ^ 2 := by
    rcases le_or_gt a 0 with h | h <;> nlinarith
  linarith [odd (x 0), odd (x 1)]

/-- The squared distance from `(1, 1)` to the even lattice is at least `2`, above the bound `1`. -/
private theorem evenLattice1_infeasible : ¬ ClosestVectorFeasible (evenLattice 1) := by
  rintro ⟨x, hx⟩
  have h2 := even_far x
  change ∑ j, (Matrix.vecMul x evenMatrix j - evenTarget j) ^ 2 ≤ ((1 : ℕ) : ℤ) ^ 2 at hx
  push_cast at hx
  exact absurd (le_trans h2 hx) (by norm_num)

/-- The decision problem rejects the well-formed even lattice with bound `1`. -/
example : WellFormed (evenLattice 1) ∧ closestVectorDec (bitEncode (evenLattice 1)) = false := by
  refine ⟨⟨by decide, by rw [evenLattice_det]; decide, rfl, by decide⟩, ?_⟩
  simp [closestVectorDec, bitDecode_bitEncode, evenLattice1_infeasible]

/-- A singular matrix is no basis, yet the target `0` is a lattice point. -/
private theorem singular_feasible :
    ClosestVectorFeasible (([[(0, 0)]], [(0, 0)], 1) : ClosestVectorInstance) :=
  ⟨fun _ => 0, by simp [Matrix.vecMul, dotProduct, basisMatrix, target, intOf, dim]⟩

/-- Well-formedness requires a nonzero determinant, so the decision problem rejects it. -/
example : ¬ WellFormed (([[(0, 0)]], [(0, 0)], 1) : ClosestVectorInstance) ∧
    closestVectorDec (bitEncode (([[(0, 0)]], [(0, 0)], 1) : ClosestVectorInstance)) = false := by
  have hw : ¬ WellFormed (([[(0, 0)]], [(0, 0)], 1) : ClosestVectorInstance) := fun h =>
    h.2.1 (by
      change (Matrix.of fun a j : Fin 1 =>
        intOf ((([[(0, 0)]] : List (List (ℕ × ℕ))).getD a []).getD j (0, 0))).det = 0
      rw [Matrix.det_fin_one]
      decide)
  exact ⟨hw, by simp [closestVectorDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: a target of the wrong length, and the bound `0`. -/
example : ¬ WellFormed (([[(1, 0)]], [], 1) : ClosestVectorInstance) ∧
    ¬ WellFormed (([[(1, 0)]], [(0, 0)], 0) : ClosestVectorInstance) :=
  ⟨fun h => absurd h.2.2.1 (by decide), fun h => absurd h.2.2.2 (by decide)⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : closestVectorDec [true] = false := by
  have h : bitDecode (α := ClosestVectorInstance) [true] = none := rfl
  simp [closestVectorDec, h]

end MetaMathlibExt.Complexity.NPComplete.ClosestVector
