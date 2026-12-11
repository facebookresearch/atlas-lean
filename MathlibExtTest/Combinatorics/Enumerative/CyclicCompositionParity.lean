/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.CyclicCompositionParity
import Mathlib.Algebra.BigOperators.Field

/-! # Parity and rotational symmetry in cyclic compositions -/

open MetaMathlibExt PowerSeries

private lemma unitPart : partSeries (setMultiplicity ({1} : Set ℕ)) = X := by
  ext n
  rw [partSeries, coeff_mk, coeff_X]
  by_cases h₀ : n = 0 <;> by_cases h₁ : n = 1 <;> simp [setMultiplicity, h₀, h₁] at *

-- For unit parts there is precisely one necklace of weight n, and its length is n.
-- Recover its odd count from the weighted divisor sum for every positive n.
example (n : ℕ) (hn : 0 < n) :
    (cyclicCompositionCountMod (setMultiplicity ({1} : Set ℕ)) 2 1 n : ℚ) =
      if Odd n then 1 else 0 := by
  have e := (cyclicCompositionCountMod_two_eq_sum ({1} : Set ℕ) n).2
  simp only [unitPart, X_subst, coeff_logSeriesMod, show 1 % 2 = 1 from rfl] at e
  rw [e, Finset.sum_filter, Finset.mul_sum]
  calc
    _ = ∑ k ∈ n.divisors, (if Odd n then (Nat.totient k : ℚ) / n else 0) := by
      apply Finset.sum_congr rfl; intro k hk
      have hdiv := Nat.dvd_of_mem_divisors hk
      have hk₀ := Nat.pos_of_mem_divisors hk
      have hd := Nat.div_pos (Nat.le_of_dvd hn hdiv) hk₀
      have prod := Nat.mul_div_cancel' hdiv
      have par : Odd n ↔ Odd k ∧ (n / k) % 2 = 1 := by
        nth_rw 1 [← prod]; rw [Nat.odd_mul, ← Nat.odd_iff]
      simp only [par]; by_cases ho : Odd k <;> by_cases hq : n / k % 2 = 1 <;>
        simp [ho, hq, hd.ne']
      have hp : (k : ℚ) * ((n / k : ℕ) : ℚ) = n := by exact_mod_cast prod
      rw [← hp]; field_simp
    _ = _ := by
      by_cases ho : Odd n
      · simp only [ho, ite_true, ← Finset.sum_div, ← Nat.cast_sum, Nat.sum_totient]
        exact div_self (by positivity)
      · simp [ho]

-- At weight six, the even class contains both necklaces 1122 and 1212. The latter
-- is periodic. Counting arrangements rather than orbits would distinguish its rotations.
example :
    let μ := setMultiplicity ({1, 2} : Set ℕ)
    cyclicCompositionCountMod μ 2 0 6 = 3 ∧ cyclicCompositionCountMod μ 2 1 6 = 2 := by
  decide

-- With six unit parts, even blocks contribute only half a necklace. The other half
-- comes from odd blocks repeated an even number of times (divisors 2 and 6).
example :
    let J := partSeries (setMultiplicity ({1} : Set ℕ))
    let term := fun s k : ℕ ↦ ((k.totient : ℚ) / k) *
      (2 * coeff (6 / k) ((logSeriesMod 2 s).subst J))
    (1 / 2 : ℚ) * ∑ k ∈ Nat.divisors 6, term 0 k = 1 / 2 ∧
    (1 / 2 : ℚ) * ∑ k ∈ (Nat.divisors 6).filter Even, term 1 k = 1 / 2 ∧
    cyclicCompositionCountMod (setMultiplicity ({1} : Set ℕ)) 2 0 6 = 1 := by
  intro J term
  have hd : Nat.divisors 6 = {1, 2, 3, 6} := by decide
  have he : (Nat.divisors 6).filter Even = {2, 6} := by decide
  have v (s : ℕ) (k : ℕ) : term s k = (k.totient : ℚ) / k *
      (2 * if 6 / k ≠ 0 ∧ 6 / k % 2 = s % 2 then ((6 / k : ℕ) : ℚ)⁻¹ else 0) := by
    simp only [term, J, unitPart, X_subst, coeff_logSeriesMod]
  have a : (1 / 2 : ℚ) * ∑ k ∈ Nat.divisors 6, term 0 k = 1 / 2 := by
    rw [hd]; norm_num [v, show (3 : ℕ).totient = 2 by decide]
  have b : (1 / 2 : ℚ) * ∑ k ∈ (Nat.divisors 6).filter Even, term 1 k = 1 / 2 := by
    rw [he]; norm_num [v, show (6 : ℕ).totient = 2 by decide]
  refine ⟨a, b, ?_⟩
  have even := (cyclicCompositionCountMod_two_eq_sum ({1} : Set ℕ) 6).1
  rw [a, b] at even; exact_mod_cast (even.trans (by norm_num : (1 / 2 : ℚ) + 1 / 2 = 1))
