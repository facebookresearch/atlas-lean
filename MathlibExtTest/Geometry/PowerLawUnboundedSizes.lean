/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Geometry.PowerLawUnboundedSizes
import Mathlib.Tactic.NormNum

/-!
# Tests for power-law bounds along unbounded sizes

The examples apply
`WantedExt.Geometry.PowerLawUnboundedSizesWanted.powerLawBoundsAlongUnboundedSizes`
on the unbounded set of natural numbers at least two. Both conclusions are checked
for the square function with exponents one and two, and for the reciprocal function
with exponents negative two and negative one. Each lower bound has coefficient one.

Source: ATLAS, "Power-law bounds along unbounded sizes"; the mathlib Community,
[`tendsto_rpow_atTop`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Pow/Asymptotics.lean#L30-L39)
and [`Real.rpow_sub`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Pow/Real.lean#L262-L263).
-/

namespace MathlibExtTest.Geometry.PowerLawUnboundedSizes

example :
    (∀ C : ℝ, 0 < C → ∀ N : ℕ, ∃ n : {n : ℕ | 2 ≤ n},
      N ≤ (n : ℕ) ∧ C * ((n : ℕ) : ℝ) < ((n : ℕ) : ℝ) ^ (2 : ℕ)) ∧
    ¬ (∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : {n : ℕ | 2 ≤ n},
      N ≤ (n : ℕ) → ((n : ℕ) : ℝ) ^ (2 : ℕ) ≤ C * ((n : ℕ) : ℝ)) := by
  have h_pos : ∀ n ∈ {n : ℕ | 2 ≤ n}, 0 < n :=
    fun _ hn => lt_of_lt_of_le (by decide : 0 < 2) hn
  have h_unbounded : ¬ BddAbove {n : ℕ | 2 ≤ n} := not_bddAbove_Ici 2
  have h_lower : ∃ c : ℝ, 0 < c ∧ ∀ n : {n : ℕ | 2 ≤ n},
      c * Real.rpow ((n : ℕ) : ℝ) 2 ≤ ((n : ℕ) : ℝ) ^ (2 : ℕ) := by
    refine ⟨1, zero_lt_one, ?_⟩
    intro n
    rw [one_mul]
    exact (Real.rpow_natCast ((n : ℕ) : ℝ) 2).le
  have h_one (x : ℝ) : Real.rpow x 1 = x := Real.rpow_one x
  simpa only [h_one] using
    WantedExt.Geometry.PowerLawUnboundedSizesWanted.powerLawBoundsAlongUnboundedSizes
      {n : ℕ | 2 ≤ n} h_pos h_unbounded (fun n => ((n : ℕ) : ℝ) ^ (2 : ℕ))
      1 2 (by norm_num) h_lower

example :
    (∀ C : ℝ, 0 < C → ∀ N : ℕ, ∃ n : {n : ℕ | 2 ≤ n},
      N ≤ (n : ℕ) ∧ C * (((n : ℕ) : ℝ) ^ (2 : ℕ))⁻¹ < (((n : ℕ) : ℝ))⁻¹) ∧
    ¬ (∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : {n : ℕ | 2 ≤ n},
      N ≤ (n : ℕ) → (((n : ℕ) : ℝ))⁻¹ ≤ C * (((n : ℕ) : ℝ) ^ (2 : ℕ))⁻¹) := by
  have h_pos : ∀ n ∈ {n : ℕ | 2 ≤ n}, 0 < n :=
    fun _ hn => lt_of_lt_of_le (by decide : 0 < 2) hn
  have h_unbounded : ¬ BddAbove {n : ℕ | 2 ≤ n} := not_bddAbove_Ici 2
  have h_lower : ∃ c : ℝ, 0 < c ∧ ∀ n : {n : ℕ | 2 ≤ n},
      c * Real.rpow ((n : ℕ) : ℝ) (-1) ≤ (((n : ℕ) : ℝ))⁻¹ := by
    refine ⟨1, zero_lt_one, ?_⟩
    intro n
    change 1 * (((n : ℕ) : ℝ) ^ (-(1 : ℝ))) ≤ (((n : ℕ) : ℝ))⁻¹
    rw [one_mul, Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_one]
  have h_neg_two (n : {n : ℕ | 2 ≤ n}) :
      Real.rpow ((n : ℕ) : ℝ) (-2) = (((n : ℕ) : ℝ) ^ (2 : ℕ))⁻¹ := by
    exact (Real.rpow_neg (Nat.cast_nonneg _) 2).trans
      (congrArg Inv.inv (Real.rpow_natCast ((n : ℕ) : ℝ) 2))
  have h_result :=
    WantedExt.Geometry.PowerLawUnboundedSizesWanted.powerLawBoundsAlongUnboundedSizes
      {n : ℕ | 2 ≤ n} h_pos h_unbounded (fun n => (((n : ℕ) : ℝ))⁻¹)
      (-2) (-1) (by norm_num) h_lower
  simpa only [h_neg_two] using h_result

end MathlibExtTest.Geometry.PowerLawUnboundedSizes
