/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Distributions.MultinomialFactorialMoment

/-! # Checks for the normalized multinomial factorial moment -/

open Finset ProbabilityTheory

-- Two copies in each of two cells: (2)₂ (2)₂ / (4)₄ = 1/6, not (2/4)⁴.
example : ((∏ _ : Bool, ((2 : ℕ).descFactorial 2 : ℝ)) /
    (4 : ℕ).descFactorial 4) = 1 / 6 := by norm_num [Nat.descFactorial]

-- When the exponent exceeds the available count the substitution gives zero.
example : ((1 : ℕ).descFactorial 2 : ℝ) * (3 : ℕ).descFactorial 2 /
    (4 : ℕ).descFactorial 4 = 0 := by norm_num [Nat.descFactorial]

-- Under equal cell probabilities the expected value of that corrected monomial is 1/16.
example : ∑ x ∈ piAntidiag (univ : Finset Bool) 4,
    ((∏ i, ((x i).descFactorial 2 : ℝ)) / (4 : ℕ).descFactorial 4) *
      multinomialReal 4 (fun _ => 1 / 2) x = 1 / 16 := by
  rw [sum_descFactorial_div_mul_multinomialReal (k := fun _ : Bool => 2) (by decide) le_rfl
    (by norm_num : ∑ _ : Bool, (1 / 2 : ℝ) = 1)]
  norm_num

-- A repeated ordered pattern: of 4! draws without replacement, 2! · 2! show this pattern.
example : let w : Fin 4 → Bool := ![false, false, true, true]
    (Fintype.card {e : Fin 4 ↪ Fin 4 // ∀ j, w (e j) = w j} : ℝ) /
      Fintype.card (Fin 4 ↪ Fin 4) = 1 / 6 := by
  intro w
  rw [fraction_matching_ordered_draws]
  have hc (i : Bool) : #{j | w j = i} = 2 := by cases i <;> decide
  simp_rw [hc]
  norm_num [Nat.descFactorial]

-- Two occurrences can be chosen and ordered in 2! ways in each of the two cells.
example : let w : Fin 4 → Bool := ![false, false, true, true]
    Fintype.card {e : Fin 4 ↪ Fin 4 // ∀ j, w (e j) = w j} = 4 := by
  intro w
  rw [card_embedding_comp_eq_prod_descFactorial]
  decide
