/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.ShortestPath.NegativeTriangleMinPlus
import Mathlib.Tactic

/-! # Tests for negative triangles and the (min,+) product

Both theorems for any finite index types, and two matrices with entries in `{-1, 0, 1} ∪ {⊤}`:
`A = [[0, 1], [⊤, -1]]` and `B = [[1, ⊤], [-1, 0]]`, whose (min,+) product is `[[0, 1], [-2, -1]]`.
With `C = [[1, ⊤], [⊤, 0]]` the pair `(1, 1)` closes a negative triangle; with
`C = [[0, 0], [2, 1]]` no pair does. The binary search with `W = 1` takes
`⌈log₂ 6⌉ = 3` rounds. A row of `⊤` gives product entries `⊤`, coded as `2W + 1`, and an empty
middle part gives no triangle at all.
-/

open Cslib.Algorithms.Lean.Matrix

namespace CSLibExtTest.NegativeTriangleMinPlus

/-! ### Any finite index types -/

section General

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

-- Detection with one (min,+) product.
example (A : Matrix I K (WithTop ℤ)) (B : Matrix K J (WithTop ℤ)) (C : Matrix I J (WithTop ℤ)) :
    HasNegativeTriangle A B C ↔
      (Finset.univ.inf fun p : I × J => minPlusProduct A B p.1 p.2 + C p.1 p.2) < 0 :=
  hasNegativeTriangle_iff_inf_minPlusProduct_add_lt A B C

-- The search with exactly `⌈log₂ (4W + 2)⌉` rounds computes the product.
example {W : ℕ} {A : Matrix I K (WithTop ℤ)} {B : Matrix K J (WithTop ℤ)}
    (hA : ∀ i k, A i k = ⊤ ∨ ∃ z : ℤ, |z| ≤ W ∧ A i k = z)
    (hB : ∀ k j, B k j = ⊤ ∨ ∃ z : ℤ, |z| ≤ W ∧ B k j = z) (i : I) (j : J) :
    minPlusProduct A B i j =
      entryOfCode W (minPlusSearch A B W (Nat.clog 2 (4 * W + 2)) i j).1 :=
  (minPlusProduct_eq_entryOfCode_minPlusSearch hA hB le_rfl i j).2.2

end General

/-! ### A concrete pair of matrices -/

def A : Matrix (Fin 2) (Fin 2) (WithTop ℤ) := ![![0, 1], ![⊤, -1]]

def B : Matrix (Fin 2) (Fin 2) (WithTop ℤ) := ![![1, ⊤], ![-1, 0]]

theorem A_bounded : ∀ i k, A i k = ⊤ ∨ ∃ z : ℤ, |z| ≤ (1 : ℕ) ∧ A i k = z := by
  intro i k
  fin_cases i <;> fin_cases k
  · exact Or.inr ⟨0, by norm_num, rfl⟩
  · exact Or.inr ⟨1, by norm_num, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨-1, by norm_num, rfl⟩

theorem B_bounded : ∀ k j, B k j = ⊤ ∨ ∃ z : ℤ, |z| ≤ (1 : ℕ) ∧ B k j = z := by
  intro k j
  fin_cases k <;> fin_cases j
  · exact Or.inr ⟨1, by norm_num, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨-1, by norm_num, rfl⟩
  · exact Or.inr ⟨0, by norm_num, rfl⟩

-- The (min,+) product is `[[0, 1], [-2, -1]]`.
theorem product : minPlusProduct A B = ![![0, 1], ![-2, -1]] := by
  funext i j
  rw [minPlusProduct_apply]
  fin_cases i <;> fin_cases j <;> decide

def C₁ : Matrix (Fin 2) (Fin 2) (WithTop ℤ) := ![![1, ⊤], ![⊤, 0]]

def C₂ : Matrix (Fin 2) (Fin 2) (WithTop ℤ) := ![![0, 0], ![2, 1]]

-- With `C₁ = [[1, ⊤], [⊤, 0]]`, the pair `(1, 1)` gives `-1 + 0 < 0`: a negative triangle.
example : HasNegativeTriangle A B C₁ := by
  rw [hasNegativeTriangle_iff_inf_minPlusProduct_add_lt, product]
  decide

-- With `C₂ = [[0, 0], [2, 1]]`, every pair gives a nonnegative value: no negative triangle.
example : ¬ HasNegativeTriangle A B C₂ := by
  rw [hasNegativeTriangle_iff_inf_minPlusProduct_add_lt, product]
  decide

-- With `W = 1` the search takes `⌈log₂ 6⌉ = 3` rounds.
example : Nat.clog 2 (4 * 1 + 2) = 3 := by decide

-- After three rounds the lower ends of the intervals give the product.
example (i j : Fin 2) :
    entryOfCode 1 (minPlusSearch A B 1 3 i j).1 = (![![0, 1], ![-2, -1]] : Matrix _ _ _) i j := by
  rw [← product, (minPlusProduct_eq_entryOfCode_minPlusSearch A_bounded B_bounded (R := 3)
    (by decide) i j).2.2]

-- The round's answer: with all midpoints `0`, the pairs returned are those with a negative
-- product entry, `(1, 0)` and `(1, 1)`.
example : (1, 0) ∈ negativeTrianglePairs A B (searchQuery fun _ _ => ((0 : ℤ), 1)) := by
  rw [(minPlusProduct_eq_entryOfCode_minPlusSearch A_bounded B_bounded (R := 3) (by decide)
    1 0).2.1 _ (by simp [searchMid]), product]
  decide

example : (0, 1) ∉ negativeTrianglePairs A B (searchQuery fun _ _ => ((0 : ℤ), 1)) := by
  rw [(minPlusProduct_eq_entryOfCode_minPlusSearch A_bounded B_bounded (R := 3) (by decide)
    0 1).2.1 _ (by simp [searchMid]), product]
  decide

/-! ### Absent entries -/

def A' : Matrix (Fin 2) (Fin 2) (WithTop ℤ) := ![![⊤, ⊤], ![0, 0]]

-- A row of `⊤` in the first matrix gives a row of `⊤` in the product, coded as `2W + 1 = 3`.
example (j : Fin 2) : minPlusProduct A' B 0 j = ⊤ := by
  rw [minPlusProduct_apply]
  fin_cases j <;> decide

example (j : Fin 2) : entryCode 1 (minPlusProduct A' B 0 j) = 3 := by
  rw [minPlusProduct_apply]
  fin_cases j <;> decide

-- With an empty middle part every product entry is `⊤` and there is no negative triangle.
example (A₀ : Matrix (Fin 2) (Fin 0) (WithTop ℤ)) (B₀ : Matrix (Fin 0) (Fin 2) (WithTop ℤ))
    (C : Matrix (Fin 2) (Fin 2) (WithTop ℤ)) : ¬ HasNegativeTriangle A₀ B₀ C := by
  rw [hasNegativeTriangle_iff_inf_minPlusProduct_add_lt]
  simp [minPlusProduct_apply]

end CSLibExtTest.NegativeTriangleMinPlus
