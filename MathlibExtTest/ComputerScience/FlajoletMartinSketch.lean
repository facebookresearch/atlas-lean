/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ComputerScience.FlajoletMartinSketch
public import Mathlib.Tactic.NormNum

/-!
# Tests for the Flajolet–Martin bitmap sketch

* `ρ(0) = L`, and `ρ(12) = 2` since `12 = 1100₂`.
* Repeating or reordering the elements of a stream does not change the bitmap.
* The least zero of the all-ones bitmap is `L`, and of the all-zeros bitmap `0` when `L ≥ 1`;
  so on the empty stream the estimate is `1 / φ`.
* The stream `0, 1, 0` over `{0, 1, 2}` has two distinct elements.
-/

set_option autoImplicit false

open MathlibExt.Probability.Streaming.FlajoletMartin

namespace MathlibExtTest.ComputerScience.FlajoletMartinSketch

/-- `ρ(0) = L`. -/
theorem rho_zero (L : ℕ) : rho L 0 = L := by
  simp [rho]

/-- `ρ(12) = 2`: the binary representation `1100` ends in two zeros. -/
theorem rho_twelve (L : ℕ) : rho L 12 = 2 := by
  have h : padicValNat 2 12 = 2 := by
    rw [Nat.padicValNat_def]
    exact multiplicity_eq_of_dvd_of_not_dvd (by norm_num) (by norm_num)
  simp [rho, h]

/-- Repeating and reordering elements does not change the bitmap. -/
theorem bitmap_dup {α : Type*} [DecidableEq α] (L : ℕ) (h : α → Fin (2 ^ L)) (a b : α) :
    bitmap L h [a, a, b] = bitmap L h [b, a] := by
  apply bitmap_eq_of_toFinset_eq
  ext x
  simp [or_comm]

/-- The least zero of the all-ones bitmap is `L`. -/
theorem leastZero_true (L : ℕ) : leastZero (fun _ : Fin L => true) = L := by
  classical
  unfold leastZero
  rw [Nat.find_eq_iff]
  refine ⟨Or.inl le_rfl, fun j hj => ?_⟩
  simp only [not_or, not_le, Bool.true_eq_false, exists_false, not_false_eq_true, and_true]
  exact hj

/-- The least zero of the all-zeros bitmap is `0` when `L ≥ 1`. -/
theorem leastZero_false (L : ℕ) (hL : 0 < L) : leastZero (fun _ : Fin L => false) = 0 := by
  classical
  unfold leastZero
  rw [Nat.find_eq_zero]
  exact Or.inr ⟨hL, rfl⟩

/-- On the empty stream the estimate is `1 / φ` when `L ≥ 1`. -/
theorem estimate_nil {α : Type*} (L : ℕ) (hL : 0 < L) (h : α → Fin (2 ^ L)) :
    estimate L h [] = 1 / phi := by
  have hB : bitmap L h [] = fun _ => false := rfl
  rw [estimate, hB, leastZero_false L hL, pow_zero]

/-- The stream `0, 1, 0` over `{0, 1, 2}` has two distinct elements. -/
theorem distinctCount_example : distinctCount ([0, 1, 0] : List (Fin 3)) = 2 := by
  rw [distinctCount_eq_card_toFinset]
  decide

end MathlibExtTest.ComputerScience.FlajoletMartinSketch
