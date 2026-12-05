/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageIsLeastLucasAverageSetOfSixDvd

/-! # Tests for multiples of six in the average set -/

open MetaMathlibExt

namespace MathlibExtTest.NumberTheory.Recurrences.LucasPeriodAverageIsLeastLucasAverageSetOfSixDvd

private def step {m : ℕ} (x : ZMod m × ZMod m) : ZMod m × ZMod m :=
  (x.2, 7 * x.2 - 7 * x.1)

-- For `(P, Q) = (7, 7)` the residues mod six agree with `(1, 1)`: the orbit of `(0, 1)` is
-- `(0, 1) → (1, 1) → (1, 0) → (0, 5) → (5, 5) → (5, 0) → (0, 1)`, so it returns after six
-- steps, but not after two or three.
example : (step (m := 6))^[2] (0, 1) ≠ (0, 1) ∧
    (step (m := 6))^[3] (0, 1) ≠ (0, 1) ∧ (step (m := 6))^[6] (0, 1) = (0, 1) := by decide

-- For any initial pair, the sum of the first six terms is `9948b - 12012a`.
example (a b : ℤ) : (6 : ℤ) ∣ b + (7 * b - 7 * a) + (7 * (7 * b - 7 * a) - 7 * b) +
    (7 * (7 * (7 * b - 7 * a) - 7 * b) - 7 * (7 * b - 7 * a)) +
    (7 * (7 * (7 * (7 * b - 7 * a) - 7 * b) - 7 * (7 * b - 7 * a)) -
      7 * (7 * (7 * b - 7 * a) - 7 * b)) +
    (7 * (7 * (7 * (7 * (7 * b - 7 * a) - 7 * b) - 7 * (7 * b - 7 * a)) -
      7 * (7 * (7 * b - 7 * a) - 7 * b)) -
      7 * (7 * (7 * (7 * b - 7 * a) - 7 * b) - 7 * (7 * b - 7 * a))) :=
  ⟨1658 * b - 2002 * a, by ring⟩

private def terms : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | k + 2 => 7 * terms (k + 1) - 7 * terms k

-- The first six Lucas terms for `(P, Q) = (7, 7)` are `1, 7, 42, 245, 1421, 8232`.
example : ∑ i ∈ Finset.Icc 1 6, terms i = 9948 := by decide
example : (6 : ℤ) ∣ 9948 := by decide

private def params : LucasSequenceParams := ⟨7, 7, by decide⟩

-- `(7, 7)` is nondegenerate: `Q = 7 ≠ 0`, and for roots `α + β = 7`, `α * β = 7`
-- the ratio `ζ = α / β` satisfies `ζ + ζ⁻¹ = 5`, so a power `ζ ^ n = 1` would force
-- `normSq ζ = 1` and hence `(ζ.re) = 5 / 2` with `(ζ.re) ^ 2 ≤ 1`.
private theorem nondegenerate_seven_seven : IsNondegenerateLucasPair 7 7 := by
  refine ⟨by decide, ?_⟩
  intro α β hsum hprod hfin
  have hβ : β ≠ 0 := by
    intro hβ0
    rw [hβ0, mul_zero] at hprod
    norm_num at hprod
  have hα : α ≠ 0 := by
    intro hα0
    rw [hα0, zero_mul] at hprod
    norm_num at hprod
  have hsq : (α + β) ^ 2 = 49 := by
    rw [hsum]
    norm_num
  have hprod' : α * β = 7 := by norm_num at hprod ⊢; exact hprod
  have hαβ : α ^ 2 + β ^ 2 = 35 := by
    have hcalc : α ^ 2 + β ^ 2 = (α + β) ^ 2 - 2 * (α * β) := by ring
    rw [hcalc, hsq, hprod']
    norm_num
  have h5 : α / β + (α / β)⁻¹ = 5 := by
    rw [inv_div]
    have hne : β * α ≠ 0 := mul_ne_zero hβ hα
    have hmul : (α / β + β / α) * (β * α) = 5 * (β * α) := by
      have e1 : (α / β) * (β * α) = α * α := by
        rw [← mul_assoc, div_mul_cancel₀ _ hβ]
      have e2 : (β / α) * (β * α) = β * β := by
        rw [mul_comm β α, ← mul_assoc, div_mul_cancel₀ _ hα]
      rw [add_mul, e1, e2]
      have hcalc2 : α * α + β * β = α ^ 2 + β ^ 2 := by ring
      rw [hcalc2, hαβ]
      have h7 : β * α = 7 := by rw [mul_comm β α]; exact hprod'
      rw [h7]
      norm_num
    exact mul_right_cancel₀ hne hmul
  obtain ⟨n, hn0, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  have hnorm1 : (Complex.normSq (α / β)) ^ n = 1 := by
    have h := congrArg Complex.normSq hpow
    rw [map_pow, Complex.normSq_one] at h
    exact h
  have hnonneg : 0 ≤ Complex.normSq (α / β) := Complex.normSq_nonneg _
  have hnorm : Complex.normSq (α / β) = 1 := by
    rcases lt_trichotomy (Complex.normSq (α / β)) 1 with h | h | h
    · have hlt := pow_lt_one₀ hnonneg h hn0.ne'
      exact False.elim ((ne_of_lt hlt) hnorm1)
    · exact h
    · have hgt := one_lt_pow₀ h hn0.ne'
      exact False.elim ((ne_of_lt hgt) hnorm1.symm)
  have hre := congrArg Complex.re h5
  simp only [Complex.add_re, Complex.inv_re, Complex.re_ofNat] at hre
  rw [hnorm, div_one] at hre
  have hu : (α / β).re = 5 / 2 := by
    have h2 : 2 * (α / β).re = 5 := by rw [two_mul]; exact hre
    rw [eq_div_iff (by norm_num : (2 : ℝ) ≠ 0), mul_comm]
    exact h2
  have hle : (α / β).re * (α / β).re ≤ 1 := by
    rw [← hnorm, Complex.normSq_apply]
    exact le_add_of_nonneg_right (mul_self_nonneg _)
  rw [hu] at hle
  norm_num at hle

-- `(P, Q) = (1, 1)` is degenerate, so the test uses `(7, 7)` with `n = 6`: `7 ≡ 1` mod `2`
-- and mod `3`, and `6` is divisible by `6`.
example :
    IsLeast {x | 6 ∣ x ∧ x ∈ lucasAverageSet params} 6 ∧
    IsLeast {x | 6 ∣ x ∧ x ∈ lucasPeriodSet params} 6 ∧ lucasAllAveragesIntegral params 6 := by
  apply isLeast_lucasAverageSet_of_six_dvd params nondegenerate_seven_seven 6 (by decide)
    (by decide)
  intro ℓ hprime hdiv
  have h6 : (6 : ℕ) = 2 * 3 := rfl
  rw [h6] at hdiv
  rcases hprime.dvd_mul.mp hdiv with h | h
  · have heq := (Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp h
    subst heq
    decide
  · have heq := (Nat.prime_dvd_prime_iff_eq hprime Nat.prime_three).mp h
    subst heq
    decide

-- The same pair works at `n = 12 = 2 ^ 2 * 3`, exercising a prime power: `7 ≡ 1` mod `2`
-- and mod `3`, and `6` divides `12`.
example :
    IsLeast {x | 12 ∣ x ∧ x ∈ lucasAverageSet params} 12 ∧
    IsLeast {x | 12 ∣ x ∧ x ∈ lucasPeriodSet params} 12 ∧
    lucasAllAveragesIntegral params 12 := by
  apply isLeast_lucasAverageSet_of_six_dvd params nondegenerate_seven_seven 12 (by decide)
    (by decide)
  intro ℓ hprime hdiv
  have h12 : (12 : ℕ) = 2 * (2 * 3) := rfl
  rw [h12] at hdiv
  rcases hprime.dvd_mul.mp hdiv with h | h
  · have heq := (Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp h
    subst heq
    decide
  · rcases hprime.dvd_mul.mp h with h2 | h3
    · have heq := (Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp h2
      subst heq
      decide
    · have heq := (Nat.prime_dvd_prime_iff_eq hprime Nat.prime_three).mp h3
      subst heq
      decide

end MathlibExtTest.NumberTheory.Recurrences.LucasPeriodAverageIsLeastLucasAverageSetOfSixDvd
