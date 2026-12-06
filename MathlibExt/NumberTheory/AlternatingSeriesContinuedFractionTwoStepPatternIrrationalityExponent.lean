/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleWith
public import MathlibExt.NumberTheory.AlternatingSeriesContinuedFraction
import Mathlib.Algebra.ContinuedFractions.Computation.Approximations
import Mathlib.Algebra.ContinuedFractions.Computation.TerminatesIffRat
import Mathlib.Algebra.ContinuedFractions.Determinant
import Mathlib.Data.EReal.Operations
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import MathlibExt.NumberTheory.ThueSiegelRoth

/-!
# Irrationality exponent of the two-step continued fraction

If $\beta \ge 1$ and all the $\omega_n$ are positive integers, the two-step alternating
series has irrationality exponent at least $2 + \beta + L$, where $L$ is the extended-real
limit superior of $\log(\omega_n)/\log(q_{2n})$. Its sum is transcendental.

## References

* Khalil Ayadi, Chiheb Ben Bechir, and Maher Saadaoui, *Continued Fractions with Predictable
  Patterns and Transcendental Numbers*, Journal of Integer Sequences 28 (2025), Article 25.1.4,
  pp. 1–11, Theorem 3. We use the convergent error bound directly instead of the formula for
  the irrationality exponent cited in the paper.
* K. F. Roth, *Rational approximation to algebraic numbers*, Mathematika 2 (1955), pp. 1–20
  (Theorem 1 of Ayadi–Ben Bechir–Saadaoui).
-/

namespace MetaMathlibExt

open Filter
open GenContFract

/-- Reduced rational approximations of the two-step pattern, from its convergents. -/
private theorem twoStepPattern_exists_rat_approximation (β : ℕ) (ω : ℕ → ℕ)
    (hω : ∀ n, 0 < ω n) (n : ℕ) (hn : 1 ≤ n) :
    let q := twoStepPatternDen β ω
    let x := ∑' i : ℕ, (-1 : ℝ) ^ i / ((q i : ℝ) * q (i + 1))
    ∃ r : ℚ, r.den = q (2 * n) ∧ 2 * n ≤ r.den ∧
      0 < |x - (r : ℝ)| ∧
      |x - (r : ℝ)| ≤ (2 : ℝ) ^ β / ((ω n : ℝ) * (r.den : ℝ) ^ (2 + β)) := by
  intro q x
  obtain ⟨-, hhead, hfirst, hblocks⟩ := twoStepPattern_alternatingSeries_contFract β ω hω
  let a : ℕ → ℕ
    | 0 => ω 0
    | j + 1 => if j % 2 = 0 then 1 else ω (j / 2 + 1) * q j ^ β
  have hrec (j : ℕ) : q (j + 2) = a (j + 1) * q (j + 1) + q j := by
    dsimp only [q, a]
    rw [twoStepPatternDen]
    split <;> simp_all only [one_mul]
  have hdigit (j : ℕ) : (GenContFract.of x).partDens.get? j = some (a j : ℝ) := by
    cases j with
    | zero => exact hfirst
    | succ j =>
      rcases (show j % 2 = 0 ∨ j % 2 = 1 by omega) with h | h
      · have hs : j + 1 = 2 * (j / 2) + 1 := by omega
        simpa [a, h, hs] using (hblocks (j / 2)).1
      · have hs : j + 1 = 2 * (j / 2) + 2 := by omega
        have hs' : j = 2 * (j / 2) + 1 := by omega
        simpa [a, h, hs, Nat.cast_mul, Nat.cast_pow, ← hs'] using (hblocks (j / 2)).2
  have hpair (j : ℕ) : (GenContFract.of x).s.get? j = some ⟨1, (a j : ℝ)⟩ := by
    obtain ⟨gp, hg, hb⟩ := exists_s_b_of_partDen (hdigit j)
    have ha : gp.a = 1 := of_partNum_eq_one (partNum_eq_s_a hg)
    simpa [← hb, ← ha] using hg
  have hinf (j : ℕ) : ¬ (GenContFract.of x).TerminatedAt j := by
    rw [terminatedAt_iff_partDen_none, hdigit]
    simp
  have hirr : Irrational x := by
    rintro ⟨r, hr⟩
    obtain ⟨j, hj⟩ := (terminates_iff_rat x).2 ⟨r, hr.symm⟩
    exact hinf j hj
  change (GenContFract.of x).h = 0 at hhead
  have hcon (j : ℕ) :
      (GenContFract.of x).dens j = (q j : ℝ) ∧ ∃ m : ℤ, (GenContFract.of x).nums j = m := by
    induction j using Nat.twoStepInduction with
    | zero =>
      exact ⟨by simp [q, twoStepPatternDen], 0, by rw [zeroth_num_eq_h, hhead, Int.cast_zero]⟩
    | one =>
      refine ⟨first_den_eq (hpair 0), 1, ?_⟩
      rw [first_num_eq (hpair 0), hhead, mul_zero, zero_add, Int.cast_one]
    | more j ih₀ ih₁ =>
      obtain ⟨hd₀, m₀, hm₀⟩ := ih₀
      obtain ⟨hd₁, m₁, hm₁⟩ := ih₁
      refine ⟨?_, (a (j + 1) : ℤ) * m₁ + m₀, ?_⟩
      · rw [dens_recurrence (hpair (j + 1)) hd₀ hd₁, hrec]
        simp
      · rw [nums_recurrence (hpair (j + 1)) hm₀ hm₁]
        simp
  have hgrow (j : ℕ) : j ≤ q j := by
    have h := succ_nth_fib_le_of_nth_den (v := x) (n := j) (.inr (hinf (j - 1)))
    rw [(hcon j).1] at h
    have hf := Nat.le_fib_add_one (j + 1)
    exact (by omega : j ≤ (j + 1).fib).trans (by exact_mod_cast h)
  have hmono : Monotone q := monotone_nat_of_le_succ fun j => by
    have h := of_den_mono (v := x) (n := j)
    rw [(hcon j).1, (hcon (j + 1)).1] at h
    exact_mod_cast h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hn)
  let i := 2 * (k + 1)
  have hi : i = 2 * k + 2 := by dsimp [i]; omega
  have hi' : i + 1 = 2 * k + 1 + 2 := by dsimp [i]; omega
  have hprev : q i ≤ 2 * q (2 * k + 1) := by
    rw [hi, hrec]
    have ha : a (2 * k + 1) = 1 := by
      have hm : (2 * k) % 2 = 0 := by omega
      simp [a, hm]
    have h2 : 2 * q (2 * k + 1) = q (2 * k + 1) + q (2 * k + 1) := two_mul _
    rw [ha, one_mul, h2]
    exact Nat.add_le_add_left (hmono (by omega)) _
  have hnext : ω (k + 1) * q i * q (2 * k + 1) ^ β ≤ q (i + 1) := by
    have ha : a (2 * k + 1 + 1) = ω (k + 1) * q (2 * k + 1) ^ β := by
      have hd : (2 * k + 1) / 2 = k := by omega
      have hm : (2 * k + 1) % 2 = 1 := by omega
      simp [a, hm, hd]
    have h2 : 2 * k + 1 + 1 = i := by dsimp [i]; omega
    rw [hi', hrec (2 * k + 1), ha, h2, mul_right_comm]
    exact Nat.le_add_right _ _
  obtain ⟨hd, m, hm⟩ := hcon i
  obtain ⟨hd', m', hm'⟩ := hcon (i + 1)
  have hdet := SimpContFract.determinant (s := SimpContFract.of x) (hinf i)
  change (GenContFract.of x).nums i * (GenContFract.of x).dens (i + 1) -
    (GenContFract.of x).dens i * (GenContFract.of x).nums (i + 1) = (-1 : ℝ) ^ (i + 1) at hdet
  rw [hd, hd', hm, hm'] at hdet
  have hdetInt : m * (q (i + 1) : ℤ) - (q i : ℤ) * m' = (-1 : ℤ) ^ (i + 1) := by
    exact_mod_cast hdet
  let e : ℤ := (-1) ^ (i + 1)
  have hcop : IsCoprime m (q i : ℤ) := by
    refine ⟨e * q (i + 1), -(e * m'), ?_⟩
    calc
      _ = e * (m * q (i + 1) - q i * m') := by ring
      _ = e * e := by rw [hdetInt]
      _ = 1 := by simp [e, ← mul_pow]
  have hpos : 0 < q i := (by dsimp [i]; omega : 0 < i).trans_le (hgrow i)
  let r : ℚ := Rat.mk' m (q i) hpos.ne' (Int.isCoprime_iff_gcd_eq_one.mp hcop)
  have hconv : (GenContFract.of x).convs i = (r : ℝ) := by
    rw [conv_eq_num_div_den, hd, hm, Rat.cast_def]
  refine ⟨r, rfl, hgrow i, abs_sub_pos.mpr (hirr.ne_rat r), ?_⟩
  have herror := abs_sub_convs_le (hinf i)
  rw [hconv, hd, hd'] at herror
  apply herror.trans
  have hposR : (0 : ℝ) < q i := by exact_mod_cast hpos
  have hposNext : (0 : ℝ) < q (i + 1) := by exact_mod_cast (Nat.zero_lt_succ i).trans_le (hgrow _)
  have hw : (0 : ℝ) < ω (k + 1) := by exact_mod_cast hω (k + 1)
  change 1 / ((q i : ℝ) * q (i + 1)) ≤
    2 ^ β / ((ω (k + 1) : ℝ) * (q i : ℝ) ^ (2 + β))
  rw [div_le_div_iff₀ (mul_pos hposR hposNext) (by positivity), one_mul, pow_add]
  have hp : (q i : ℝ) ^ β ≤ (2 * (q (2 * k + 1) : ℝ)) ^ β := by
    gcongr
    exact_mod_cast hprev
  rw [mul_pow] at hp
  have hnextR : (ω (k + 1) : ℝ) * q i * (q (2 * k + 1) : ℝ) ^ β ≤ q (i + 1) := by
    exact_mod_cast hnext
  calc
    _ ≤ (ω (k + 1) : ℝ) * ((q i : ℝ) ^ 2 * (2 ^ β * (q (2 * k + 1) : ℝ) ^ β)) := by
      gcongr
    _ = 2 ^ β * ((q i : ℝ) * ((ω (k + 1) : ℝ) * q i * (q (2 * k + 1) : ℝ) ^ β)) := by ring
    _ ≤ _ := by gcongr

/-- **Irrationality exponent of the two-step pattern.** Let $\beta \ge 1$ be a natural number,
let $(\omega_n)_{n \ge 0}$ be positive integers, let $(q_n)_{n \ge 0}$ be the convergent
denominators of the two-step pattern for $\beta$ and $(\omega_n)$, and let
$x = \sum_{i \ge 0} (-1)^i / (q_i q_{i+1})$. Let $L$ be the limit superior, in the extended real
numbers, of $\ln \omega_n / \ln q_{2n}$ as $n \to \infty$. Then $x$ is Liouville with exponent $p$
for every real $p < 2 + \beta + L$, that is, for each such $p$ there is a constant $C$ such that
$0 < |x - m/k| < C / k^p$ for infinitely many positive integers $k$, each with some integer $m$.
Moreover $2 + \beta \le 2 + \beta + L$, and $x$ is transcendental.

In other words, the irrationality exponent of $x$ satisfies $\mu(x) \ge 2 + \beta + L$, where $L$
may be $+\infty$.

Source: Khalil Ayadi, Chiheb Ben Bechir, and Maher Saadaoui, *Continued Fractions with
Predictable Patterns and Transcendental Numbers*, Journal of Integer Sequences 28 (2025),
Article 25.1.4, Theorem 3. -/
public theorem twoStepPattern_irrationalityExponent (β : ℕ) (hβ : 1 ≤ β) (ω : ℕ → ℕ)
    (hω : ∀ n, 0 < ω n) :
    let q := twoStepPatternDen β ω
    let x := ∑' i : ℕ, (-1 : ℝ) ^ i / ((q i : ℝ) * q (i + 1))
    let L : EReal := Filter.limsup (fun n : ℕ =>
      ((Real.log (ω n) / Real.log (q (2 * n)) : ℝ) : EReal)) Filter.atTop
    (∀ p : ℝ, (p : EReal) < 2 + β + L → LiouvilleWith p x) ∧
      (2 + β : EReal) ≤ 2 + β + L ∧ Transcendental ℤ x := by
  intro q x L
  have hL : 0 ≤ L := by
    refine le_limsup_of_frequently_le
      (((eventually_ge_atTop (1 : ℕ)).mono fun n hn => ?_).frequently)
    obtain ⟨r, hr, -, -⟩ := twoStepPattern_exists_rat_approximation β ω hω n hn
    apply EReal.coe_nonneg.mpr
    apply div_nonneg <;> apply Real.log_nonneg
    · exact_mod_cast hω n
    · change r.den = q (2 * n) at hr
      rw [← hr]
      exact_mod_cast r.pos
  have hbase : (2 + β : EReal) ≤ 2 + β + L := by
    simpa using add_le_add_right hL (2 + β)
  have hrat (p : ℝ) (hp : (p : EReal) < 2 + β + L) (K : ℕ) :
      ∃ r : ℚ, K ≤ r.den ∧ 0 < |x - (r : ℝ)| ∧
        |x - (r : ℝ)| < (2 : ℝ) ^ β / (r.den : ℝ) ^ p := by
    have hlt : ((p - (2 + (β : ℝ)) : ℝ) : EReal) < L := by
      rw [EReal.coe_sub]
      apply EReal.sub_lt_of_lt_add
      rwa [add_comm L]
    have hfreq := frequently_lt_of_lt_limsup (u := fun n : ℕ =>
      ((Real.log (ω n) / Real.log (q (2 * n)) : ℝ) : EReal)) (f := atTop) (h := hlt)
    obtain ⟨n, hn, hratio⟩ := frequently_atTop.1 hfreq (max K 1)
    have hn₁ : 1 ≤ n := (le_max_right _ _).trans hn
    obtain ⟨r, hr, hgrow, hne, herr⟩ := twoStepPattern_exists_rat_approximation β ω hω n hn₁
    change r.den = q (2 * n) at hr
    have hratioReal := EReal.coe_lt_coe_iff.mp hratio
    rw [← hr] at hratioReal
    have hden : (1 : ℝ) < r.den := by
      exact_mod_cast (show 1 < r.den from (by omega : 1 < 2 * n).trans_le hgrow)
    have hpos : (0 : ℝ) < r.den := zero_lt_one.trans hden
    have hw : (0 : ℝ) < ω n := by exact_mod_cast hω n
    have hpow : (r.den : ℝ) ^ (p - (2 + (β : ℝ))) < ω n :=
      (Real.rpow_lt_iff_lt_log hpos hw).2 ((lt_div_iff₀ (Real.log_pos hden)).1 hratioReal)
    have hbound : (r.den : ℝ) ^ p < (ω n : ℝ) * (r.den : ℝ) ^ (2 + β) := calc
      _ = (r.den : ℝ) ^ (p - (2 + (β : ℝ))) * (r.den : ℝ) ^ (2 + β) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hpos]
        push_cast
        ring_nf
      _ < _ := mul_lt_mul_of_pos_right hpow (by positivity)
    have hK : K ≤ r.den := ((le_max_left _ _).trans hn).trans ((by omega : n ≤ 2 * n).trans hgrow)
    refine ⟨r, hK, hne, herr.trans_lt ?_⟩
    exact div_lt_div_of_pos_left (by positivity) (by positivity) hbound
  have happrox (p : ℝ) (hp : (p : EReal) < 2 + β + L) : LiouvilleWith p x := by
    refine ⟨(2 : ℝ) ^ β, frequently_atTop.2 fun K => ?_⟩
    obtain ⟨r, hr, hne, herr⟩ := hrat p hp K
    have hne' : x ≠ (r : ℝ) := sub_ne_zero.mp (abs_pos.mp hne)
    refine ⟨r.den, hr, r.num, ?_, ?_⟩
    · simpa only [Rat.cast_def] using hne'
    · simpa only [Rat.cast_def] using herr
  refine ⟨happrox, hbase, ?_⟩
  have hp : ((5 / 2 : ℝ) : EReal) < 2 + β + L := by
    apply lt_of_lt_of_le _ hbase
    change ((5 / 2 : ℝ) : EReal) < ((2 + (β : ℝ) : ℝ) : EReal)
    have hβ' : (1 : ℝ) ≤ β := by exact_mod_cast hβ
    exact EReal.coe_lt_coe_iff.mpr (by linarith)
  have hirr : Irrational x := (happrox _ hp).irrational (by norm_num)
  intro halgInt
  have halg : IsAlgebraic ℚ x := halgInt.extendScalars (by
    intro a b hab
    exact_mod_cast hab)
  let e : ℝ := 1 / 4
  let S : Set ℚ := {r | |x - (r : ℝ)| < 1 / (r.den : ℝ) ^ (2 + e)}
  have hS : S.Finite :=
    MathlibExt.NumberTheory.ThueSiegelRothWanted.thue_siegel_roth x halg hirr e (by norm_num [e])
  obtain ⟨N, hN⟩ := (hS.image Rat.den).bddAbove
  have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ e) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num [e])).comp tendsto_natCast_atTop_atTop
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hpow.eventually (eventually_ge_atTop ((2 : ℝ) ^ β)))
  obtain ⟨r, hr, -, herr⟩ := hrat _ hp (max (N + 1) K)
  have hrK := hK r.den ((le_max_right _ _).trans hr)
  have hpos : (0 : ℝ) < r.den := by positivity
  have hrS : r ∈ S := by
    apply herr.trans_le
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc
      _ ≤ (r.den : ℝ) ^ e * (r.den : ℝ) ^ (2 + e) := by gcongr
      _ = (r.den : ℝ) ^ (5 / 2 : ℝ) := by rw [← Real.rpow_add hpos]; norm_num [e]
  have hle := hN (Set.mem_image_of_mem Rat.den hrS)
  exact (lt_of_lt_of_le (Nat.lt_succ_self N) ((le_max_left _ _).trans hr)).not_ge hle

end MetaMathlibExt
