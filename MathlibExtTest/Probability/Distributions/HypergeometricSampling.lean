/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Distributions.HypergeometricSampling

/-! # Tests of the marked-item count in a uniform sample -/

open Finset ProbabilityTheory
open scoped ENNReal

-- The exact support has both upper bounds and a lower bound from the supply of unmarked items.
example {α : Type*} [DecidableEq α] {P M : Finset α} (hM : M ⊆ P) {n : ℕ}
    (hn : n ≤ P.card) (k : ℕ) :
    k ∈ ((PMF.uniformFinset (P.powersetCard n) (powersetCard_nonempty.mpr hn)).map
      (fun S ↦ (S ∩ M).card)).support ↔ k ≤ n ∧ k ≤ M.card ∧ n - k ≤ P.card - M.card := by
  rw [map_uniformFinset_powersetCard_card_inter hM hn, PMF.mem_support_iff, hypergeometric_apply]
  by_cases hk : k ≤ n
  · have hpos : (0 : ℝ) < P.card.choose n := by exact_mod_cast Nat.choose_pos hn
    rw [hypergeometricReal_of_le hk, ENNReal.ofReal_div_of_pos hpos,
      ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    simp only [hk, true_and, ENNReal.ofReal_natCast, ne_eq, ENNReal.div_eq_zero_iff,
      ENNReal.natCast_ne_top, or_false, mul_ne_zero_iff, Nat.cast_ne_zero, Nat.choose_ne_zero_iff]
  · simp [hk, hypergeometricReal_of_lt (lt_of_not_ge hk)]

-- Two draws from five items, two marked: exactly one marked with probability 3/5.
example :
    ((PMF.uniformFinset ((range 5).powersetCard 2) (by decide)).map
      (fun S ↦ (S ∩ range 2).card)) 1 = ENNReal.ofReal (3 / 5) := by
  rw [map_uniformFinset_powersetCard_card_inter (range_mono (by decide)) (by decide),
    hypergeometric_apply]
  norm_num [hypergeometricReal, Nat.choose]

-- With only two unmarked items, four draws cannot contain just one marked item.
example :
    ((PMF.uniformFinset ((range 5).powersetCard 4) (by decide)).map
      (fun S ↦ (S ∩ range 3).card)) 1 = 0 := by
  rw [map_uniformFinset_powersetCard_card_inter (range_mono (by decide)) (by decide),
    hypergeometric_apply]
  norm_num [hypergeometricReal, Nat.choose]

-- The empty population admits the empty sample, with zero marked items surely.
example :
    ((PMF.uniformFinset ((∅ : Finset ℕ).powersetCard 0) (by decide)).map
      (fun S ↦ (S ∩ ∅).card)) 0 = 1 := by
  rw [map_uniformFinset_powersetCard_card_inter (empty_subset _) (by decide), hypergeometric_apply]
  simp [hypergeometricReal]

-- A census of five items, three marked, returns exactly three marked items.
example :
    ((PMF.uniformFinset ((range 5).powersetCard 5) (by decide)).map
      (fun S ↦ (S ∩ range 3).card)) 3 = 1 := by
  rw [map_uniformFinset_powersetCard_card_inter (range_mono (by decide)) (by decide),
    hypergeometric_apply]
  norm_num [hypergeometricReal]
