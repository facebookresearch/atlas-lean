/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import MathlibExt.NumberTheory.OddGreedyChoice

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.OddGreedyExpansion

/-!
# Rational numbers with two-term odd greedy expansion

For a positive fraction $n/d$ with first odd greedy denominator $x$, set $r = nx-d$.
The expansion has exactly two terms if and only if $0 < r < 2n$ and $2r$ divides $nx^2$.
Comparing prime exponents gives the parameterization with an even positive numerator $n$, a
remainder parameter $0 < r < 2n$ with $v_2(2r) \le v_2(n)$, and a nonnegative parameter $t$.

## References

* Joel Louwsma and Joseph Martino, *Rational Numbers with Two-Term Odd Greedy Expansion*,
  INTEGERS 25 (2025), Article A46, pp. 1–7, Lemma 2 and Theorem 3 (pp. 3–5).
  https://math.colgate.edu/~integers/z46/z46.pdf
-/

namespace MathlibExt.NumberTheory.OddGreedyExpansionWanted

private def requiredExponent (n r p : ℕ) : ℕ :=
  (padicValNat p (2 * r) - padicValNat p n + 1) / 2

private def denomFactor (n r : ℕ) : ℕ :=
  ∏ p ∈ r.primeFactors, p ^ requiredExponent n r p

private theorem denomFactor_ne_zero (n r : ℕ) : denomFactor n r ≠ 0 := by
  exact Finset.prod_ne_zero_iff.mpr fun _ hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero

private theorem factorization_denomFactor (n r p : ℕ) :
    (denomFactor n r).factorization p =
      if p ∈ r.primeFactors then requiredExponent n r p else 0 := by
  have hzero (j : ℕ) (hj : j ∈ r.primeFactors) (hjp : j ≠ p) :
      (j ^ requiredExponent n r j).factorization p = 0 := by
    rw [(Nat.prime_of_mem_primeFactors hj).factorization_pow, Finsupp.single_eq_of_ne hjp.symm]
  unfold denomFactor
  rw [Nat.factorization_prod_apply fun _ hj =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors hj).ne_zero]
  by_cases hp : p ∈ r.primeFactors
  · rw [ite_eq_left hp, Finset.sum_eq_single_of_mem p hp hzero]
    exact Nat.factorization_pow_self (Nat.prime_of_mem_primeFactors hp)
  · rw [ite_eq_right hp]
    exact Finset.sum_eq_zero fun j hj => hzero j hj (ne_of_mem_of_not_mem hj hp)

private theorem odd_denomFactor {n r : ℕ} (h₂ : padicValNat 2 (2 * r) ≤ padicValNat 2 n) :
    Odd (denomFactor n r) := by
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd,
    Nat.prime_two.dvd_iff_one_le_factorization (denomFactor_ne_zero n r),
    factorization_denomFactor]
  simp [requiredExponent, Nat.sub_eq_zero_of_le h₂]

-- Once the prime 2 has been accounted for, each prime in `r` contributes
-- exactly the exponent forced by the square of the first denominator.
private theorem two_mul_dvd_iff {n r x : ℕ} (hn : n ≠ 0) (hr : r ≠ 0) (hx : Odd x) :
    2 * r ∣ n * x ^ 2 ↔ padicValNat 2 (2 * r) ≤ padicValNat 2 n ∧ denomFactor n r ∣ x := by
  have hpow (p : ℕ) : (n * x ^ 2).factorization p = n.factorization p + 2 * x.factorization p := by
    rw [pow_two, Nat.factorization_mul hn (mul_ne_zero hx.pos.ne' hx.pos.ne'),
      Nat.factorization_mul hx.pos.ne' hx.pos.ne']
    simp only [Finsupp.add_apply, two_mul]
  have hv₂ : (n * x ^ 2).factorization 2 = n.factorization 2 := by
    rw [hpow, Nat.factorization_eq_zero_of_not_dvd hx.not_two_dvd_nat, mul_zero, add_zero]
  have hexp {p : ℕ} (hp : p.Prime) :
      requiredExponent n r p = ((2 * r).factorization p - n.factorization p + 1) / 2 := by
    simp only [requiredExponent, Nat.padicValNat_def, Nat.multiplicity_eq_factorization hp]
  rw [← Nat.factorization_le_iff_dvd (mul_ne_zero (by decide) hr)
    (mul_ne_zero hn (pow_ne_zero _ hx.pos.ne')),
    ← Nat.factorization_le_iff_dvd (denomFactor_ne_zero n r) hx.pos.ne',
    Finsupp.le_def, Finsupp.le_def,
    Nat.padicValNat_def, Nat.padicValNat_def, Nat.multiplicity_eq_factorization Nat.prime_two,
    Nat.multiplicity_eq_factorization Nat.prime_two]
  constructor
  · intro h
    refine ⟨hv₂ ▸ h 2, fun p => ?_⟩
    rw [factorization_denomFactor]
    by_cases hp : p ∈ r.primeFactors
    · rw [ite_eq_left hp, hexp (Nat.prime_of_mem_primeFactors hp)]
      have hle := h p
      rw [hpow] at hle
      omega
    · rw [ite_eq_right hp]
      exact Nat.zero_le _
  · rintro ⟨h₂, h⟩ p
    by_cases hp₂ : p = 2
    · subst p
      rwa [hv₂]
    by_cases hp : p ∈ r.primeFactors
    · have hle := h p
      rw [factorization_denomFactor, ite_eq_left hp, hexp (Nat.prime_of_mem_primeFactors hp)] at hle
      rw [hpow]
      omega
    · by_cases hprime : p.Prime
      · have hnot : ¬ p ∣ 2 * r := by
          intro hdvd
          rcases hprime.dvd_mul.mp hdvd with htwo | hr'
          · exact hp₂ ((Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp htwo)
          · exact hp (Nat.mem_primeFactors.mpr ⟨hprime, hr', hr⟩)
        rw [Nat.factorization_eq_zero_of_not_dvd hnot]
        exact Nat.zero_le _
      · rw [Nat.factorization_eq_zero_of_not_prime _ hprime]
        exact Nat.zero_le _

private theorem sub_unitFraction_eq {n d x r : ℕ} (hd : 0 < d) (hx : 0 < x)
    (h : d + r = n * x) :
    (n : ℚ) / d - 1 / (x : ℚ) = (r : ℚ) / ((d : ℚ) * x) := by
  have hc : (d : ℚ) + (r : ℚ) = (n : ℚ) * (x : ℚ) := by exact_mod_cast h
  field_simp [Nat.cast_ne_zero.mpr hd.ne', Nat.cast_ne_zero.mpr hx.ne']
  rw [← hc, add_sub_cancel_left]

/-- **Theorem 3**: a positive rational has a two-term odd greedy expansion if and only
if it equals `n / (n (∏_{p ∣ r} p^{a_p}) (1 + 2t) - r)` for an even positive `n`, an
integer `0 < r < 2n` with `v₂(2r) ≤ v₂(n)`, a nonnegative integer `t`, and
`a_p = max(⌈(v_p(2r) - v_p(n)) / 2⌉, 0)`.

Stated for the value of the fraction (the expansion depends only on it); "two terms" is
the odd greedy choice `x₁`, then the odd greedy choice `x₂` of the remainder, leaving
remainder `0`. The exponent is written in `ℕ` as `(v_p(2r) - v_p(n) + 1) / 2` with
truncated subtraction, which equals `max(⌈(v_p(2r) - v_p(n)) / 2⌉, 0)`.

Source: Joel Louwsma and Joseph Martino, *Rational Numbers with Two-Term Odd Greedy
Expansion*, INTEGERS 25 (2025), Article A46, Theorem 3 (`integers-2025-A46-thm-3`). -/
public theorem twoTermOddGreedy_iff (q : ℚ) :
    (∃ x₁ x₂ : ℕ, MetaMathlibExt.IsOddGreedyChoice q x₁ ∧
        MetaMathlibExt.IsOddGreedyChoice (q - 1 / (x₁ : ℚ)) x₂ ∧
          q - 1 / (x₁ : ℚ) - 1 / (x₂ : ℚ) = 0) ↔
      ∃ n r t : ℕ, Even n ∧ 0 < r ∧ r < 2 * n ∧
        padicValNat 2 (2 * r) ≤ padicValNat 2 n ∧
        q = (n : ℚ) / (((n * (∏ p ∈ r.primeFactors,
          p ^ ((padicValNat p (2 * r) - padicValNat p n + 1) / 2)) * (1 + 2 * t) : ℕ) : ℚ) -
            (r : ℚ)) := by
  constructor
  · rintro ⟨x₁, x₂, h₁, h₂, hrem⟩
    have hnum : 0 < q.num := Rat.num_pos.mpr h₁.pos_r
    let n := q.num.toNat
    let d := q.den
    have hn : 0 < n := by
      dsimp [n]
      omega
    have hd : 0 < d := q.den_pos
    have hfrac : q = (n : ℚ) / (d : ℚ) := by
      rw [← q.num_div_den]
      congr 1
      exact_mod_cast (Int.toNat_of_nonneg hnum.le).symm
    let r := n * x₁ - d
    have hfirst := (isOddGreedyChoice_iff n d x₁ hn hd h₁.odd).mp (hfrac ▸ h₁)
    have hrdef : d + r = n * x₁ := Nat.add_sub_of_le hfirst.1
    have hrlt : r < 2 * n := by omega
    have hrem' : q - 1 / (x₁ : ℚ) = (r : ℚ) / ((d : ℚ) * x₁) :=
      hfrac.symm ▸ sub_unitFraction_eq hd h₁.pos_d hrdef
    have hr : 0 < r := by
      by_contra! hnr
      have hz : r = 0 := Nat.eq_zero_of_le_zero hnr
      have hpos := h₂.pos_r
      rw [hrem', hz] at hpos
      simp at hpos
    have hcross : r * x₂ = d * x₁ := by
      have he := hrem'.symm.trans (sub_eq_zero.mp hrem)
      have hc := (div_eq_div_iff (mul_ne_zero (Nat.cast_ne_zero.mpr hd.ne')
        (Nat.cast_ne_zero.mpr h₁.pos_d.ne')) (Nat.cast_ne_zero.mpr h₂.pos_d.ne')).mp he
      rw [one_mul] at hc
      exact_mod_cast hc
    have hmul : n * x₁ ^ 2 = r * (x₁ + x₂) := by
      calc
        n * x₁ ^ 2 = (d + r) * x₁ := by rw [hrdef]; ring
        _ = r * (x₁ + x₂) := by rw [add_mul, Nat.mul_add, hcross, add_comm]
    have heven := h₁.odd.add_odd h₂.odd
    have hdiv : 2 * r ∣ n * x₁ ^ 2 := by
      obtain ⟨k, hk⟩ := heven.two_dvd
      exact ⟨k, by rw [hmul, hk]; ring⟩
    have hnEven : Even n := even_iff_two_dvd.mpr <|
      (Nat.prime_two.dvd_mul.mp (dvd_trans (dvd_mul_right 2 r) hdiv)).resolve_right
        (h₁.odd.pow (n := 2)).not_two_dvd_nat
    obtain ⟨hv₂, D, hD⟩ := (two_mul_dvd_iff hn.ne' hr.ne' h₁.odd).mp hdiv
    obtain ⟨t, ht⟩ := (Nat.odd_mul.mp (hD ▸ h₁.odd)).2.exists_bit1
    refine ⟨n, r, t, hnEven, hr, hrlt, hv₂, ?_⟩
    have hden : (d : ℚ) + (r : ℚ) = (n * x₁ : ℕ) := by exact_mod_cast hrdef
    rw [hD, ht, Nat.add_comm (2 * t) 1, ← mul_assoc] at hden
    change q = (n : ℚ) / ((↑(n * denomFactor n r * (1 + 2 * t) : ℕ) : ℚ) - r)
    rw [← hden, add_sub_cancel_right, hfrac]
  · rintro ⟨n, r, t, -, hr, hrlt, hv₂, hfrac⟩
    let x := denomFactor n r * (1 + 2 * t)
    have hx : Odd x := (odd_denomFactor hv₂).mul ((Even.mul_right even_two t).one_add)
    have hn : 0 < n := by omega
    obtain ⟨k, hk⟩ := (two_mul_dvd_iff hn.ne' hr.ne' hx).mpr ⟨hv₂, ⟨1 + 2 * t, rfl⟩⟩
    have hrx : r < n * x := by
      by_cases he : x = 1
      · rw [he, mul_one]
        have hle := Nat.le_of_dvd hn (show 2 * r ∣ n from ⟨k, by simpa [he] using hk⟩)
        omega
      · have hx₂ : 2 ≤ x := by have := hx.pos; omega
        exact hrlt.trans_le (by simpa [mul_comm 2 n] using Nat.mul_le_mul_left n hx₂)
    let d := n * x - r
    have hd : 0 < d := Nat.sub_pos_of_lt hrx
    have hddef : d + r = n * x := Nat.sub_add_cancel hrx.le
    have hdcast : (d : ℚ) + (r : ℚ) = (n * x : ℕ) := by exact_mod_cast hddef
    change q = (n : ℚ) / ((↑(n * denomFactor n r * (1 + 2 * t) : ℕ) : ℚ) - r) at hfrac
    rw [mul_assoc, ← show x = denomFactor n r * (1 + 2 * t) from rfl,
      ← hdcast, add_sub_cancel_right] at hfrac
    have hprod : r * (2 * k) = r * x + d * x := by
      calc
        r * (2 * k) = n * x ^ 2 := by rw [hk]; ring
        _ = (d + r) * x := by rw [hddef]; ring
        _ = r * x + d * x := by rw [add_mul, add_comm]
    have hlt : x < 2 * k := (Nat.mul_lt_mul_left hr).mp <| by
      rw [hprod]
      exact Nat.lt_add_of_pos_right (Nat.mul_pos hd hx.pos)
    obtain ⟨x₂, hk₂⟩ := Nat.exists_eq_add_of_le hlt.le
    have hx₂ : Odd x₂ := by
      rw [Nat.odd_iff] at hx ⊢
      omega
    have hcross : r * x₂ = d * x := by
      rw [hk₂, Nat.mul_add] at hprod
      exact Nat.add_left_cancel hprod
    have hrem : q - 1 / (x : ℚ) = 1 / (x₂ : ℚ) := by
      rw [hfrac, sub_unitFraction_eq hd hx.pos hddef]
      apply (div_eq_div_iff (mul_ne_zero (Nat.cast_ne_zero.mpr hd.ne')
        (Nat.cast_ne_zero.mpr hx.pos.ne')) (Nat.cast_ne_zero.mpr hx₂.pos.ne')).mpr
      rw [one_mul]
      exact_mod_cast hcross
    refine ⟨x, x₂, ?_, ?_, sub_eq_zero.mpr hrem⟩
    · rw [hfrac]
      exact (isOddGreedyChoice_iff n d x hn hd hx).mpr (by omega)
    · rw [hrem]
      exact (isOddGreedyChoice_iff 1 x₂ x₂ Nat.one_pos hx₂.pos hx₂).mpr (by simp)

end MathlibExt.NumberTheory.OddGreedyExpansionWanted
