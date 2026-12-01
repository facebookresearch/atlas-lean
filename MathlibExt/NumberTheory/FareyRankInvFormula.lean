/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.FareyRankTwoDivPeriod
import Mathlib.Tactic.FieldSimp

/-!
# The rank of a unit fraction in a Farey sequence

The rank of `1 / k` in the Farey sequence `F_n` is the sum, over the numerators `j`, of the number
of fractions with numerator `j` below `1 / k`. A fraction `j / b` lies below `1 / k` exactly when
`k * j < b`, so no fraction with numerator `j > ⌊n / k⌋` contributes, and for the other numerators
the count is the one given by the Möbius–totient formula for equal numerators.

## References

* Rogelio Tomás García, "Farey Fractions with Equal Numerators and the Rank of Unit Fractions",
  INTEGERS 24 (2024), Article A63, Theorem 2.
-/

namespace MathlibExt.NumberTheory.FareyNumeratorWanted

open Finset

@[expose] public section

/-- A fraction `j / b` is below `1 / k` exactly when `k * j < b`. -/
private lemma div_lt_inv_iff {j b k : ℕ} (hb : 0 < b) (hk : 0 < k) :
    (j : ℚ) / b < 1 / (k : ℚ) ↔ k * j < b := by
  have hbq : (0 : ℚ) < b := by exact_mod_cast hb
  have hkq : (0 : ℚ) < k := by exact_mod_cast hk
  rw [div_lt_div_iff₀ hbq hkq, one_mul, mul_comm (j : ℚ)]
  norm_cast

/-- No fraction `j / b` with `b ≤ n ≤ k * j` lies below `1 / k`. -/
private lemma fareyNumeratorCountBelow_eq_zero {n j k : ℕ} (hj : 0 < j) (hk : 0 < k)
    (hjn : n ≤ k * j) : fareyNumeratorCountBelow n j (1 / (k : ℚ)) = 0 := by
  rw [fareyNumeratorCountBelow, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro b hb hcop
  obtain ⟨hjb, hbn⟩ := Finset.mem_Icc.mp hb
  have := (div_lt_inv_iff (hj.trans_le hjb) hk).mp hcop.2
  omega

/-- The count of fractions with numerator `j` below `1 / k` is given by the formula for equal
numerators whenever `k * j ≤ n`. -/
private lemma fareyNumeratorCountBelow_inv_formula_of_le {n j k : ℕ} (hj : 0 < j) (hk : 0 < k)
    (hkj : k * j ≤ n) :
    (fareyNumeratorCountBelow n j (1 / (k : ℚ)) : ℚ) =
      (n : ℚ) * Nat.totient j / j - (k : ℚ) * Nat.totient j -
        ∑ d ∈ j.divisors,
          (ArithmeticFunction.moebius d : ℚ) * (((n % d : ℕ) : ℚ) / d) := by
  rcases hkj.lt_or_eq with hlt | heq
  · have hjn : j < n := lt_of_le_of_lt (Nat.le_mul_of_pos_left j hk) hlt
    exact fareyNumeratorCountBelow_inv_formula j n k hj hjn hk hlt
  · rw [fareyNumeratorCountBelow_eq_zero hj hk heq.ge]
    have hmod : ∀ d ∈ j.divisors, ((n % d : ℕ) : ℚ) = 0 := by
      intro d hd
      have : d ∣ n := by
        rw [← heq]
        exact Dvd.dvd.mul_left (Nat.dvd_of_mem_divisors hd) k
      simp [Nat.mod_eq_zero_of_dvd this]
    rw [Finset.sum_eq_zero (fun d hd => by rw [hmod d hd]; simp), ← heq]
    have hjq : (j : ℚ) ≠ 0 := by exact_mod_cast hj.ne'
    push_cast
    field_simp
    ring

set_option linter.unusedVariables false in
/-- **Theorem 2**: for `0 < k ≤ n`, with `q = ⌊n/k⌋`,
`I_n(1/k) = n ∑_{j ≤ q} φ(j)/j - k Φ(q)
  - ∑_{j ≤ q} ∑_{d ∣ j} μ(d) {n/d}`.

Source: Rogelio Tomás García, "Farey Fractions with
Equal Numerators and the Rank of Unit Fractions",
INTEGERS 24 (2024), Article A63, Theorem 2. -/
theorem fareyRank_inv_formula (k n : ℕ)
    (hk : 0 < k) (hkn : k ≤ n) :
    (fareyRank n (1 / (k : ℚ)) : ℚ) =
      (n : ℚ) * ∑ j ∈ Finset.Icc 1 (n / k), (Nat.totient j : ℚ) / j -
        (k : ℚ) * ∑ j ∈ Finset.Icc 1 (n / k), (Nat.totient j : ℚ) -
        ∑ j ∈ Finset.Icc 1 (n / k), ∑ d ∈ j.divisors,
          (ArithmeticFunction.moebius d : ℚ) * (((n % d : ℕ) : ℚ) / d) := by
  rw [fareyRank_eq_sum_fareyNumeratorCountBelow, Nat.cast_sum]
  have hsub : Finset.Icc 1 (n / k) ⊆ Finset.Icc 1 n := by
    refine Finset.Icc_subset_Icc le_rfl ?_
    exact Nat.div_le_self n k
  rw [← Finset.sum_subset hsub (f := fun j => (fareyNumeratorCountBelow n j (1 / (k : ℚ)) : ℚ))
    (fun j hj hjn => ?_)]
  · have hterm : ∀ j ∈ Finset.Icc 1 (n / k),
        (fareyNumeratorCountBelow n j (1 / (k : ℚ)) : ℚ) =
          (n : ℚ) * ((Nat.totient j : ℚ) / j) - (k : ℚ) * Nat.totient j -
            ∑ d ∈ j.divisors,
              (ArithmeticFunction.moebius d : ℚ) * (((n % d : ℕ) : ℚ) / d) := by
      intro j hj
      obtain ⟨hj1, hjq⟩ := Finset.mem_Icc.mp hj
      rw [fareyNumeratorCountBelow_inv_formula_of_le hj1 hk (by
        have := (Nat.le_div_iff_mul_le hk).mp hjq
        simpa [mul_comm] using this), mul_div_assoc]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
  · have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hj : n / k < j := by
      by_contra h
      exact hjn (Finset.mem_Icc.mpr ⟨hj1, not_lt.mp h⟩)
    have : n < k * j := by
      have := (Nat.div_lt_iff_lt_mul hk).mp hj
      simpa [mul_comm] using this
    rw [fareyNumeratorCountBelow_eq_zero hj1 hk this.le, Nat.cast_zero]

end

end MathlibExt.NumberTheory.FareyNumeratorWanted
