/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Factorization.Root
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# The local-global principle for `n`-th powers in `ℚ`

A rational number is an `n`-th power in `ℚ` if and only if it is an `n`-th power in `ℝ` and in
every `ℚ_[p]`. This extends `Rat.isSquare_of_isSquare_real_of_forall_isSquare_padic` (the case
`n = 2`) to every exponent.

## Main statements

* `Rat.exists_pow_eq_of_exists_pow_eq_real_of_forall_padic`: a rational number that is an `n`-th
  power in `ℝ` and in every `ℚ_[p]` is an `n`-th power in `ℚ`.
* `Rat.exists_pow_eq_iff_exists_pow_eq_real_and_forall_padic`: the equivalence.

The proof follows the source: an `n`-th power in `ℚ_[p]` has `p`-adic valuation divisible by `n`,
so the numerator and denominator of `r` are `n`-th powers up to sign (Mathlib's
`Nat.floorRoot`), and the sign is settled in `ℝ` when `n` is even.

## References

* K. Conrad, *The local-global principle*, expository note,
  <https://kconrad.math.uconn.edu/blurbs/gradnumthy/localglobal.pdf>, Section 5, Theorem 5.1 and
  its proof, p. 6.
-/

public section

namespace Rat

/-- A natural number all of whose prime exponents are divisible by `n ≠ 0` is an `n`-th power. -/
private lemma exists_natPow_eq_of_dvd_factorization {n a : ℕ} (hn : n ≠ 0)
    (h : ∀ p, n ∣ a.factorization p) : ∃ c : ℕ, c ^ n = a := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact ⟨0, zero_pow hn⟩
  refine ⟨Nat.floorRoot n a, Nat.eq_of_factorization_eq
    (pow_ne_zero _ (Nat.floorRoot_ne_zero.2 ⟨hn, ha⟩)) ha fun p => ?_⟩
  rw [Nat.factorization_pow, Nat.factorization_floorRoot, Finsupp.smul_apply,
    Finsupp.floorDiv_apply, smul_eq_mul, Nat.floorDiv_eq_div,
    Nat.mul_div_cancel' (h p)]

/-- **A rational number that is an $n$-th power at every place is an $n$-th power.** Let $n$ be
a natural number and $r \in \mathbb{Q}$. If $x^n = r$ has a solution $x \in \mathbb{R}$ and a
solution $x \in \mathbb{Q}_p$ for every prime $p$, then $r = s^n$ for some $s \in \mathbb{Q}$.

Source: K. Conrad, *The local-global principle*, expository note, Section 5, Theorem 5.1 (the
"if" direction) and its proof, p. 6. The case $n = 0$, where the hypothesis says $r = 1$, is
derived here. -/
theorem exists_pow_eq_of_exists_pow_eq_real_of_forall_padic {n : ℕ} {r : ℚ}
    (hreal : ∃ x : ℝ, x ^ n = r) (hpadic : ∀ (p : ℕ) [Fact p.Prime], ∃ x : ℚ_[p], x ^ n = r) :
    ∃ s : ℚ, s ^ n = r := by
  rcases eq_or_ne n 0 with rfl | hn
  · obtain ⟨x, hx⟩ := hreal
    refine ⟨1, ?_⟩
    rw [pow_zero] at hx ⊢
    exact_mod_cast hx
  rcases eq_or_ne r 0 with rfl | hr0
  · exact ⟨0, zero_pow hn⟩
  -- `n` divides every `p`-adic valuation of `r`.
  have hval : ∀ p : ℕ, p.Prime → (n : ℤ) ∣ padicValRat p r := by
    intro p hp
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨x, hx⟩ := hpadic p
    have hv := congrArg Padic.valuation hx
    rw [Padic.valuation_pow, Padic.valuation_ratCast] at hv
    exact ⟨_, hv.symm⟩
  -- Hence `n` divides every prime exponent of the numerator and of the denominator.
  have key : ∀ p, n ∣ r.num.natAbs.factorization p ∧ n ∣ r.den.factorization p := by
    intro p
    by_cases hp : p.Prime
    · have h1 : padicValRat p r =
          (r.num.natAbs.factorization p : ℤ) - r.den.factorization p := by
        rw [padicValRat_def, Nat.factorization_def _ hp, Nat.factorization_def _ hp]
        rfl
      have h2 : r.num.natAbs.factorization p = 0 ∨ r.den.factorization p = 0 := by
        rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
        exact Rat.num_or_den_zero_padicVal r hp
      have h3 := hval p hp
      rw [h1] at h3
      rcases h2 with h | h
      · rw [h, Nat.cast_zero, zero_sub, dvd_neg, Int.natCast_dvd_natCast] at h3
        exact ⟨h ▸ dvd_zero n, h3⟩
      · rw [h, Nat.cast_zero, sub_zero, Int.natCast_dvd_natCast] at h3
        exact ⟨h3, h ▸ dvd_zero n⟩
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  obtain ⟨c₁, hc₁⟩ := exists_natPow_eq_of_dvd_factorization hn fun p => (key p).1
  obtain ⟨c₂, hc₂⟩ := exists_natPow_eq_of_dvd_factorization hn fun p => (key p).2
  have habs : ((c₁ : ℚ) / c₂) ^ n = |r| := by
    rw [div_pow, ← Nat.cast_pow, ← Nat.cast_pow, hc₁, hc₂, Nat.cast_natAbs, Int.cast_abs,
      ← abs_of_pos (Nat.cast_pos.2 r.den_pos : (0 : ℚ) < r.den), ← abs_div, Rat.num_div_den]
  rcases le_or_gt 0 r with h | h
  · exact ⟨c₁ / c₂, by rw [habs, abs_of_nonneg h]⟩
  · -- A negative real number is not an even power, so `n` is odd.
    have hodd : Odd n := by
      refine Nat.not_even_iff_odd.1 fun he => ?_
      obtain ⟨x, hx⟩ := hreal
      have h0 : (0 : ℝ) ≤ r := hx ▸ he.pow_nonneg x
      exact (not_le.2 h) (by exact_mod_cast h0)
    exact ⟨-(c₁ / c₂), by rw [hodd.neg_pow, habs, abs_of_neg h, neg_neg]⟩

/-- **The local-global principle for $n$-th powers in $\mathbb{Q}$.** Let $n$ be a natural number
and $r \in \mathbb{Q}$. Then $r = s^n$ for some $s \in \mathbb{Q}$ if and only if $x^n = r$ has a
solution $x \in \mathbb{R}$ and a solution $x \in \mathbb{Q}_p$ for every prime $p$.

Source: K. Conrad, *The local-global principle*, expository note, Section 5, Theorem 5.1 and its
proof, p. 6. The case $n = 0$, where both sides say $r = 1$, is derived here. -/
theorem exists_pow_eq_iff_exists_pow_eq_real_and_forall_padic {n : ℕ} {r : ℚ} :
    (∃ s : ℚ, s ^ n = r) ↔
      (∃ x : ℝ, x ^ n = r) ∧ ∀ (p : ℕ) [Fact p.Prime], ∃ x : ℚ_[p], x ^ n = r := by
  refine ⟨fun ⟨s, hs⟩ => ⟨⟨s, ?_⟩, fun p _ => ⟨s, ?_⟩⟩,
    fun h => exists_pow_eq_of_exists_pow_eq_real_of_forall_padic h.1 h.2⟩
  · rw [← hs, Rat.cast_pow]
  · rw [← hs, Rat.cast_pow]

end Rat
