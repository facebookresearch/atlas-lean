/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.Harmonic.Defs
public import MathlibExt.NumberTheory.WilsonQuotientsExistsNatEqWilsonQuotientZPlusIff
import MathlibExt.NumberTheory.WilsonQuotientPrimality
import MathlibExt.NumberTheory.WilsonFermatQuotient
import MathlibExt.NumberTheory.WilsonGlaisherCongruence
import MathlibExt.NumberTheory.WilsonQuotients
import Mathlib.NumberTheory.Padics.WithVal

/-!
# A Bernoulli–harmonic congruence for Wilson quotients

## References

* Ivan V. Morozov, [*On Quotients of a More General Theorem of Wilson*](https://math.colgate.edu/~integers/z93/z93.pdf),
  INTEGERS 25 (2025), Article A93, §3.1, eqs. (5)–(7), pp. 5–6, and Theorem 6, p. 8.
-/

open Finset

namespace MathlibExt.NumberTheory.WilsonQuotientsWanted

open WilsonFaulhaberWanted

variable (p : ℕ) [Fact p.Prime]

private noncomputable abbrev O := (Rat.padicValuation p).valuationSubring.toSubring

private lemma inv_integral {k : ℕ} (hk : ¬p ∣ k) : (k : ℚ)⁻¹ ∈ O p := by
  change Rat.padicValuation p _ ≤ 1
  rw [map_inv₀, Rat.padicValuation_natCast,
    Int.padicValuation_eq_one_iff.mpr (by exact_mod_cast hk)]
  simp

private lemma integral_den {u : ℚ} (hu : u / p ∈ O p) : (p : ℤ) ∣ u.num := by
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  let v := Rat.padicValuation p
  have hp : v p < 1 := Int.padicValuation_lt_one_iff.mpr (dvd_refl _)
  have hsub : v (u / p) ≤ 1 := hu
  have hval : v u < 1 := by
    conv_lhs => rw [← div_mul_cancel₀ u hpq, map_mul]
    exact (mul_le_of_le_one_left zero_le hsub).trans_lt hp
  apply Int.padicValuation_lt_one_iff.mp
  change v (u.num : ℚ) < 1
  have hd : (u.den : ℚ) ≠ 0 := by exact_mod_cast u.den_ne_zero
  rw [(div_eq_iff hd).mp u.num_div_den, map_mul]
  exact (mul_le_of_le_one_right zero_le (Int.padicValuation_le_one p _)).trans_lt hval

-- Von Staudt–Clausen allows a single factor p in the denominator of any Bernoulli number.
private lemma bernoulli_mul_mem (hp2 : p ≠ 2) (j : ℕ) : (p : ℚ) * bernoulli j ∈ O p := by
  rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ho
  · rw [← two_mul]
    obtain ⟨a, ha⟩ := Bernoulli.vonStaudt_clausen k
    rw [show bernoulli (2*k) = a - _ from eq_sub_of_add_eq ha.symm, mul_sub, mul_sum]
    apply (O p).sub_mem ((O p).mul_mem (natCast_mem _ _) (intCast_mem _ _))
    apply (O p).sum_mem
    intro q hq
    have hqp := (mem_filter.mp hq).2.1
    by_cases he : p = q
    · subst q; simp [(Fact.out : p.Prime).ne_zero]
    · simpa only [one_div] using (O p).mul_mem (natCast_mem _ p)
        (inv_integral p (fun hd ↦ he ((Nat.prime_dvd_prime_iff_eq
          (Fact.out : p.Prime) hqp).mp hd)))
  · by_cases h : j = 1
    · subst j
      simpa [bernoulli_one, div_eq_mul_inv] using (O p).mul_mem (natCast_mem _ p)
        ((O p).neg_mem (inv_integral p (k := 2) (by
          intro hd
          exact hp2 (((Nat.dvd_prime Nat.prime_two).mp hd).resolve_left
            (Fact.out : p.Prime).ne_one))))
    · have hj : 1 < j := by obtain ⟨k, hk⟩ := ho; omega
      simp [bernoulli_eq_zero_of_odd ho hj]

private def S (p m : ℕ) : ℤ := ∑ k ∈ range p, (k : ℤ) ^ m

-- The next-to-leading Faulhaber term vanishes (its Bernoulli index is odd).
private lemma faulhaber_error (hp2 : p ≠ 2) :
    ((S p (2*(p-1)) : ℚ) - p * bernoulli (2*(p-1))) / (p : ℚ)^2 ∈ O p := by
  let m := 2*(p-1)
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  let t (i : ℕ) := bernoulli i * ((m+1).choose i : ℚ) * (p : ℚ)^(m+1-i) / (m+1 : ℕ)
  have hs : (S p m : ℚ) = ∑ i ∈ range (m+1), t i := by
    simpa [S, t] using sum_range_pow p m
  have hm : t m = p * bernoulli m := by
    simp [t, Nat.choose_succ_self_right]
    field_simp
  change ((S p m : ℚ) - p * bernoulli m) / _ ∈ _
  rw [hs, sum_range_succ, hm, add_sub_cancel_right, sum_div]
  have hinv : ¬p ∣ m + 1 := by
    dsimp [m]; intro hd
    have hd' : p ∣ 2*p := dvd_mul_left _ _
    have := Nat.dvd_sub hd' hd
    rw [show 2*p-(2*(p-1)+1)=1 by omega] at this
    exact hp.not_dvd_one this
  apply (O p).sum_mem
  intro j hj
  have hj' := mem_range.mp hj
  by_cases hj1 : j+1=m
  · have hodd : Odd j := ⟨p-2, by dsimp [m] at hj1; omega⟩
    have hjlt : 1 < j := by dsimp [m] at hj1; omega
    simp [t, bernoulli_eq_zero_of_odd hodd hjlt]
  · have hj3 : m+1-j = (m-2-j) + 3 := by omega
    have he : t j / (p : ℚ)^2 = (p * bernoulli j) * ((m+1).choose j : ℚ) *
        (p : ℚ)^(m-2-j) * (((m+1 : ℕ):ℚ))⁻¹ := by
      dsimp only [t]; rw [hj3, pow_add]; field_simp
    rw [he]
    exact (O p).mul_mem ((O p).mul_mem ((O p).mul_mem (bernoulli_mul_mem p hp2 j)
      (natCast_mem _ _)) ((O p).pow_mem (natCast_mem _ _) _)) (inv_integral p hinv)

-- Summing the squares of k^(p−1) = 1 + p q_p(k) modulo p² and applying Lerch's congruence.
omit [Fact p.Prime] in
private lemma sum_two_dvd (hp : p.Prime) (hp2 : p ≠ 2) :
    (p : ℤ)^2 ∣ S p (2*(p-1)) - ((p:ℤ)-1 + 2*((Nat.factorial (p-1):ℤ)+1)) := by
  let I := Icc 1 (p-1)
  let R := ZMod (p^2)
  let q (k : I) : R := Int.fermatQuotient p hp (k.1 : ℤ) (isCoprime_intCast_of_mem_Icc hp k.2)
  have hk (k : I) : (k.1 : R)^(p-1) = 1 + (p : R)*q k := by
    have h := congrArg (fun z : ℤ ↦ (z : R))
      (Int.natCast_mul_fermatQuotient p hp (k.1:ℤ) (isCoprime_intCast_of_mem_Icc hp k.2))
    dsimp [q]; push_cast at h; linear_combination -h
  have hz : (p:R)^2 = 0 := by exact_mod_cast (ZMod.natCast_self (p^2))
  have hterm (k : I) : (k.1:R)^(2*(p-1)) = 1 + 2*((p:R)*q k) := by
    rw [Nat.mul_comm, pow_mul, hk]; linear_combination (q k)^2 * hz
  have hfac := wilson_mod_prime_sq p hp hp2
  change _ = -1 + (p:R) * ∑ k ∈ I.attach, q k at hfac
  rw [mul_sum] at hfac
  have he : (S p (2*(p-1)):R) = ∑ k ∈ I.attach, (k.1:R)^(2*(p-1)) := by
    rw [sum_attach I (fun k : ℕ ↦ (k:R)^(2*(p-1)))]
    have hI : I = Ico 1 p := by
      dsimp [I]; rw [← Ico_add_one_right_eq_Icc, Nat.sub_add_cancel hp.one_le]
    rw [hI, sum_Ico_eq_sub _ hp.one_le]
    simp [S, zero_pow (show 2*(p-1) ≠ 0 by have := hp.one_lt; omega)]
  change ((p^2 : ℕ) : ℤ) ∣ _
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  push_cast
  rw [he]; simp_rw [hterm]; rw [sum_add_distrib, ← mul_sum]
  simp only [sum_const, card_attach, Nat.card_Icc, nsmul_eq_mul, mul_one, I]
  rw [show p-1+1-1 = p-1 by omega, Nat.cast_sub hp.one_le, Nat.cast_one]
  linear_combination -2*hfac

private lemma wilson_bernoulli_error (hp : p.Prime) (hp2 : p ≠ 2) :
    (wilsonQuotientM 0 p - (bernoulli (2*(p-1)) - bernoulli (p-1))) / p ∈ O p := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  let f : ℚ := (Nat.factorial (p-1) : ℚ)
  have hg : (f - (p * bernoulli (p-1) - p)) / (p:ℚ)^2 ∈ O p := by
    have hg := wilson_mod_prime_sq_bernoulli p hp
    change Rat.padicValuation p _ ≤ 1
    apply (Padic.norm_rat_le_one_iff_padicValuation_le_one p).mp
    rw [Padic.eq_padicNorm]
    have hn : padicNorm p ((p:ℚ)^2) = (p:ℚ)^(-2:ℤ) := by simp [pow_two, zpow_neg]
    exact_mod_cast (show padicNorm p ((f - (p * bernoulli (p-1) - p)) / (p:ℚ)^2) ≤ 1 by
      rw [padicNorm.div, hn, div_le_one (zpow_pos (Nat.cast_pos.mpr hp.pos) _)]; exact hg)
  obtain ⟨z, hz⟩ := sum_two_dvd p hp hp2
  have hs : ((S p (2*(p-1)):ℚ) - ((p:ℚ)-1+2*(f+1))) / (p:ℚ)^2 ∈ O p := by
    have he : (S p (2*(p-1)):ℚ) - ((p:ℚ)-1+2*(f+1)) = (p:ℚ)^2 * (z:ℚ) := by
      dsimp only [f]
      exact_mod_cast hz
    rw [he, mul_div_cancel_left₀ _ (pow_ne_zero _ hp0)]
    exact intCast_mem _ z
  have hf := faulhaber_error p hp2
  convert (O p).sub_mem ((O p).sub_mem hf hs) hg using 1
  simp only [wilsonQuotientM, pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, Nat.sub_zero, f]
  field_simp; ring

private lemma quotient_integral (hp : p.Prime) {k : ℕ} (hk : k < p) :
    wilsonQuotientM k p ∈ O p := by
  have h := (neg_one_pow_mul_factorial_mul_factorial_modEq_neg_one_iff p k hp.one_le hk).mpr
    (.inr hp)
  obtain ⟨z, hz⟩ := Int.modEq_iff_dvd.mp h
  have hq : wilsonQuotientM k p = (-z : ℤ) := by
    rw [wilsonQuotientM, div_eq_iff (by exact_mod_cast hp.ne_zero : (p:ℚ) ≠ 0)]
    push_cast
    have hh := congrArg (Int.cast : ℤ → ℚ) hz
    push_cast at hh
    linear_combination -hh
  rw [hq]; exact intCast_mem _ _

omit [Fact p.Prime] in
private lemma quotient_step (hp : p.Prime) {k : ℕ} (hk : k + 1 < p) :
    wilsonQuotientM (k+1) p - wilsonQuotientM k p + ((k+1:ℕ):ℚ)⁻¹ =
      p * (wilsonQuotientM (k+1) p / (k+1 : ℕ)) := by
  have hsub : p-k-1 = (p-(k+1)-1)+1 := by omega
  have hcast : ((p-k-1:ℕ):ℚ) = (p:ℚ) - (k+1) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have hfac : (Nat.factorial (p-k-1):ℚ) = (p-(k+1):ℚ) * Nat.factorial (p-(k+1)-1) := by
    conv_lhs => rw [hsub, Nat.factorial_succ, ← hsub, Nat.cast_mul, hcast]
  have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  simp only [wilsonQuotientM, Nat.factorial_succ k, Nat.cast_mul, hfac, pow_succ, Nat.cast_add_one]
  field_simp; ring

private lemma harmonic_error (hp : p.Prime) (k : ℕ) (hk : k < p) :
    (wilsonQuotientM k p - wilsonQuotientM 0 p + harmonic k) / p ∈ O p := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hd := inv_integral p (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) hk)
    have he := (O p).add_mem (ih (by omega)) ((O p).mul_mem (quotient_integral p hp hk) hd)
    convert he using 1
    rw [harmonic_succ]
    have h := quotient_step p hp hk
    field_simp at h ⊢
    linear_combination h

/-- **A Bernoulli–harmonic congruence for the sign-adjusted Wilson quotient sum.** Let $p$ be an
odd prime, let $B_m$ denote the Bernoulli numbers, and let $H_k = \sum_{j=1}^{k} 1/j$ denote the
harmonic numbers, with $H_0 = 0$. Then $p$ divides the numerator, in lowest terms, of the
rational number

$$Z^+(p) - \Bigl(B_{2(p-1)} - B_{p-1} - \sum_{k=0}^{p-1} (-1)^k H_k\Bigr),$$

where $Z^+(p)$ is Morozov's sign-adjusted Wilson quotient sum.

This is the congruence obtained by summing the paper's Equation (7).

Source: Ivan V. Morozov, "On Quotients of a More General
Theorem of Wilson", Theorem 6 and Equation (7). -/
public theorem prime_dvd_num_wilsonQuotientZPlus_sub_bernoulli_alternating
    (p : ℕ) (hp : p.Prime) (hpodd : p % 2 = 1) :
    (p : ℤ) ∣ (wilsonQuotientZPlus p -
      (bernoulli (2 * (p - 1)) - bernoulli (p - 1) -
        ∑ k ∈ Finset.range p, (-1 : ℚ) ^ k * harmonic k)).num := by
  let : Fact p.Prime := ⟨hp⟩
  have hodd := Nat.odd_iff.mpr hpodd
  have hp2 : p ≠ 2 := by omega
  have hsum : (∑ k ∈ range p, (-1:ℚ)^k) = 1 := by
    have he := geom_sum_mul (-1:ℚ) p
    rw [hodd.neg_one_pow] at he
    linarith
  have hsign (k : ℕ) : wilsonQuotientMPlus k p = (-1:ℚ)^k * wilsonQuotientM k p := by
    have h2 : ((-1:ℚ)^k)^2 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
    rw [wilsonQuotientMPlus, wilsonQuotientM, ← mul_div_assoc, mul_add, mul_one, ← mul_assoc,
      ← pow_two, h2, one_mul]
  apply integral_den
  have hcor : (∑ k ∈ range p, (-1:ℚ)^k *
      ((wilsonQuotientM k p - wilsonQuotientM 0 p + harmonic k) / p)) ∈ O p := by
    exact (O p).sum_mem fun k hk ↦ (O p).mul_mem ((O p).pow_mem ((O p).neg_mem (O p).one_mem) _)
      (harmonic_error p hp k (mem_range.mp hk))
  have herr := (O p).add_mem hcor (wilson_bernoulli_error p hp hp2)
  convert herr using 1
  simp_rw [wilsonQuotientZPlus, hsign, ← mul_div_assoc, mul_add, mul_sub]
  rw [← sum_div, sum_add_distrib, sum_sub_distrib, ← sum_mul, hsum, one_mul]
  ring

end MathlibExt.NumberTheory.WilsonQuotientsWanted
