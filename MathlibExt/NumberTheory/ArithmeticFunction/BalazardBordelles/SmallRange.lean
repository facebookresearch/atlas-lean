/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kernel-verified small-range bounds for the summatory Möbius function

Proves unconditionally, using Lean's kernel (`decide +kernel`, no `native_decide`):

* `abs_sum_moebius_div_le_one`: $|\sum_{1 \le n \le N} \mu(n)/n| \le 1$ for all $N \in \mathbb{N}$.
* `moebius_div_bound_part_b_small`: $|\sum_{n \le x} \mu(n)/n| < 546 / (\log x)^2$
  for $1 < x < 33$.
* `moebius_div_bound_part_a_small`: $|\sum_{n \le x} \mu(n)/n| < 0.19 / \log x$
  for $33 \le x \le 6000$.
* `sum_abs_mertensSum_684`: $\sum_{k=1}^{684} |\sum_{n=1}^k \mu(n)| = 2232$.
-/

namespace MetaMathlibExt.BalazardBordelles

open scoped ArithmeticFunction.Moebius

private noncomputable def mNat (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, (μ n : ℝ) / n

private lemma mNat_zero : mNat 0 = 0 := by simp [mNat]

private lemma mNat_succ (N : ℕ) :
    mNat (N + 1) = mNat N + (μ (N + 1) : ℝ) / (N + 1 : ℕ) := by
  unfold mNat
  rw [show Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
  rw [Finset.sum_insert (by simp)]
  ring

/-! ### Part 1: Elementary bound `|m(x)| ≤ 1` and `(1, 33)` case for Part (b) -/

private lemma sum_moebius_div_floor_eq_one {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (μ n : ℝ) * ((N / n : ℕ) : ℝ) = 1 := by
  have h1 : ∑ n ∈ Finset.Icc 1 N, (μ n : ℝ) * ((N / n : ℕ) : ℝ) =
      ∑ k ∈ Finset.Icc 1 N, ∑ d ∈ k.divisors, (μ d : ℝ) := by
    have hL : ∀ n ∈ Finset.Icc 1 N,
        (μ n : ℝ) * ((N / n : ℕ) : ℝ) = ∑ _j ∈ Finset.Icc 1 (N / n), (μ n : ℝ) := by
      intro n _; simp [mul_comm]
    rw [Finset.sum_congr rfl hL]
    rw [← Finset.sum_sigma (Finset.Icc 1 N) (fun n => Finset.Icc 1 (N / n)) (fun p => (μ p.1 : ℝ)),
        ← Finset.sum_sigma (Finset.Icc 1 N) (fun k => k.divisors) (fun p => (μ p.2 : ℝ))]
    refine Finset.sum_nbij (fun p => ⟨p.1 * p.2, p.1⟩) ?_ ?_ ?_ ?_
    · rintro ⟨n, j⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
      refine ⟨⟨Nat.mul_pos hp.1.1 hp.2.1, by
        rw [mul_comm]; exact (Nat.le_div_iff_mul_le hp.1.1).mp hp.2.2⟩,
        dvd_mul_right n j, (Nat.mul_pos hp.1.1 hp.2.1).ne'⟩
    · rintro ⟨n₁, j₁⟩ hp₁ ⟨n₂, j₂⟩ hp₂ heq
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc] at hp₁ hp₂
      have hn : n₁ = n₂ := by
        have := congr_arg Sigma.snd heq; simpa using this
      subst hn
      have hmul : n₁ * j₁ = n₁ * j₂ := congr_arg Sigma.fst heq
      have hj : j₁ = j₂ := Nat.eq_of_mul_eq_mul_left hp₁.1.1 hmul
      subst hj; rfl
    · rintro ⟨k, d⟩ hk
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hk
      have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hk.2.1 hk.1.1
      have hdle : d ≤ k := Nat.le_of_dvd hk.1.1 hk.2.1
      refine ⟨⟨d, k / d⟩, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc]
        refine ⟨⟨hd0, hdle.trans hk.1.2⟩, Nat.div_pos hdle hd0, Nat.div_le_div_right hk.1.2⟩
      · exact Sigma.ext (Nat.mul_div_cancel' hk.2.1) (heq_of_eq rfl)
    · rintro ⟨n, j⟩ _; rfl
  rw [h1]
  have hdiv : ∀ k ∈ Finset.Icc 1 N, ∑ d ∈ k.divisors, (μ d : ℝ) = if k = 1 then 1 else 0 := by
    intro k hk
    have hk0 : k ≠ 0 := Nat.ne_zero_of_lt (Finset.mem_Icc.mp hk).1
    have hZ : ∑ d ∈ k.divisors, (μ d : ℤ) = if k = 1 then 1 else 0 := by
      have h := congr_arg (fun f : ArithmeticFunction ℤ => f k)
        ArithmeticFunction.moebius_mul_coe_zeta
      simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply,
        ArithmeticFunction.natCoe_apply] at h
      rw [← h, Nat.sum_divisorsAntidiagonal
        (fun d e => (μ d : ℤ) * ((ArithmeticFunction.zeta e : ℕ) : ℤ))]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdiv0 : k / d ≠ 0 :=
        Nat.div_ne_zero_iff.mpr ⟨ne_zero_of_dvd_ne_zero hk0 (Nat.dvd_of_mem_divisors hd),
          Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) (Nat.dvd_of_mem_divisors hd)⟩
      simp [ArithmeticFunction.zeta_apply, hdiv0]
    by_cases hk1 : k = 1
    · subst hk1; simp
    · simp only [hk1, ↓reduceIte] at hZ ⊢; exact_mod_cast hZ
  rw [Finset.sum_congr rfl hdiv]
  simp [hN]

/-- **Elementary bound $|\sum_{1 \le n \le N} \mu(n)/n| \le 1$.** For every natural number $N$,
the weighted Möbius partial sum satisfies $|\sum_{1 \le n \le N} \mu(n) / n| \le 1$. -/
public theorem abs_sum_moebius_div_le_one (N : ℕ) :
    |∑ n ∈ Finset.Icc 1 N, (μ n : ℝ) / n| ≤ 1 := by
  change |mNat N| ≤ 1
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [mNat]
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hdiff : |(N : ℝ) * mNat N - 1| ≤ (N : ℝ) - 1 := by
    conv_lhs => rw [← sum_moebius_div_floor_eq_one hN]
    rw [mNat, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hsplit :
        ∑ n ∈ Finset.Icc 1 N, ((N : ℝ) * ((μ n : ℝ) / n) - (μ n : ℝ) * ((N / n : ℕ) : ℝ)) =
        ∑ n ∈ Finset.Icc 2 N, (μ n : ℝ) * ((N : ℝ) / n - ((N / n : ℕ) : ℝ)) := by
      have hIcc : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have h1 : (N : ℝ) * ((μ 1 : ℝ) / (1 : ℕ)) - (μ 1 : ℝ) * ((N / 1 : ℕ) : ℝ) = 0 := by
        simp
      rw [h1, zero_add]
      refine Finset.sum_congr rfl fun n _ => by ring
    rw [hsplit]
    calc |∑ n ∈ Finset.Icc 2 N, (μ n : ℝ) * ((N : ℝ) / n - ((N / n : ℕ) : ℝ))|
        ≤ ∑ n ∈ Finset.Icc 2 N, |(μ n : ℝ) * ((N : ℝ) / n - ((N / n : ℕ) : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ Finset.Icc 2 N, (1 : ℝ) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn0 : 0 < n := by linarith [(Finset.mem_Icc.mp hn).1]
          have hμ : |(μ n : ℝ)| ≤ 1 := by
            by_cases h : Squarefree n
            · simp [ArithmeticFunction.moebius_apply_of_squarefree h]
            · have : μ n = 0 := by unfold ArithmeticFunction.moebius; simp [h]
              simp [this]
          have hfrac : |(N : ℝ) / n - ((N / n : ℕ) : ℝ)| ≤ 1 := by
            have hnr : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn0
            have hle : ((N / n : ℕ) : ℝ) ≤ (N : ℝ) / n := by
              rw [le_div_iff₀ hnr]
              exact_mod_cast Nat.div_mul_le_self N n
            have hlt : (N : ℝ) / n ≤ ((N / n : ℕ) : ℝ) + 1 := by
              rw [div_le_iff₀ hnr]
              have h1 : N < (N / n + 1) * n := by
                have hdm := Nat.div_add_mod N n
                have hmod := Nat.mod_lt N hn0
                nlinarith
              have h2 : (N : ℝ) ≤ ((N / n + 1 : ℕ) : ℝ) * n := by exact_mod_cast h1.le
              push_cast at h2
              linarith
            rw [abs_of_nonneg (sub_nonneg.mpr hle)]
            linarith
          rw [abs_mul]
          nlinarith [abs_nonneg (μ n : ℝ), abs_nonneg ((N : ℝ) / n - ((N / n : ℕ) : ℝ))]
      _ = (N : ℝ) - 1 := by
          simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
          have : N + 1 - 2 = N - 1 := by omega
          rw [this, Nat.cast_sub hN, Nat.cast_one]
  have hNm : |(N : ℝ) * mNat N| ≤ (N : ℝ) := by
    have h1 := abs_sub_abs_le_abs_sub ((N : ℝ) * mNat N) 1
    simp only [abs_one] at h1
    linarith
  rw [abs_mul, abs_of_pos hNpos] at hNm
  exact (le_div_iff₀' hNpos).mpr (by linarith) |>.trans_eq (div_self hNpos.ne')

/-- **Small-range quadratic-logarithm bound for $\sum_{n \le x} \mu(n)/n$.** For every real
number $x$ with $1 < x < 33$,
$$\left|\sum_{1 \le n \le \lfloor x \rfloor} \frac{\mu(n)}{n}\right| < \frac{546}{(\log x)^2}.$$ -/
public theorem moebius_div_bound_part_b_small {x : ℝ} (hx1 : 1 < x) (hx33 : x < 33) :
    |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (μ n : ℝ) / n| < 546 / (Real.log x) ^ 2 := by
  have hlog_pos : 0 < Real.log x := Real.log_pos hx1
  have hlog_lt : Real.log x < 4 := by
    have hexp4 : (33 : ℝ) < Real.exp 4 := by
      have h1 := Real.exp_one_gt_d9
      have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h4]
      calc (33 : ℝ) < (2.7182818283 : ℝ) ^ 4 := by norm_num
        _ < Real.exp 1 ^ 4 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
    calc Real.log x < Real.log 33 := Real.log_lt_log (by linarith) hx33
      _ < Real.log (Real.exp 4) := Real.log_lt_log (by norm_num) hexp4
      _ = 4 := Real.log_exp 4
  have hsq : (Real.log x) ^ 2 < 16 := by nlinarith
  have hm : |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (μ n : ℝ) / n| ≤ 1 := abs_sum_moebius_div_le_one ⌊x⌋₊
  have h546 : (1 : ℝ) < 546 / (Real.log x) ^ 2 := by
    rw [lt_div_iff₀ (sq_pos_of_pos hlog_pos)]
    linarith
  linarith

/-! ### Part 2: Fast computable Möbius function and soundness for `1 ≤ n < 79^2` -/

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73]

private def muLoop : List ℕ → ℕ → ℤ → ℤ
  | [], r, s => if r = 1 then s else -s
  | p :: ps, r, s =>
    if p * p > r then
      if r = 1 then s else -s
    else if r % p = 0 then
      let q := r / p
      if q % p = 0 then 0 else muLoop ps q (-s)
    else
      muLoop ps r s

private def muFast (n : ℕ) : ℤ :=
  muLoop smallPrimes n 1

private lemma prime_of_lt_sq_and_no_small_dvd {r B : ℕ} (hr2 : 2 ≤ r) (hrlt : r < B * B)
    (hno : ∀ q : ℕ, q.Prime → q < B → ¬ q ∣ r) : r.Prime := by
  by_contra hnp
  have hmin_p : r.minFac.Prime := Nat.minFac_prime (by omega)
  have hmin_dvd : r.minFac ∣ r := Nat.minFac_dvd r
  have hmin_sq : r.minFac * r.minFac ≤ r := by
    have := Nat.minFac_sq_le_self (by omega) hnp
    simpa [sq] using this
  have hmin_lt : r.minFac < B := by nlinarith
  exact hno r.minFac hmin_p hmin_lt hmin_dvd

private lemma muLoop_sound : ∀ (ps : List ℕ) (r : ℕ) (s : ℤ),
    (∀ p ∈ ps, p.Prime ∧ p < 79) →
    ps.Pairwise (· < ·) →
    1 ≤ r →
    r < 79 * 79 →
    (∀ q : ℕ, q.Prime → q < 79 → q ∣ r → q ∈ ps) →
    muLoop ps r s = s * (μ r : ℤ)
  | [], r, s, _, _, hr1, hrlt, hcov => by
    simp only [muLoop]
    by_cases h1 : r = 1
    · subst h1; simp
    · simp only [h1, ↓reduceIte]
      have hpr : r.Prime := prime_of_lt_sq_and_no_small_dvd (by omega) hrlt
        (fun q hqp hq79 hqd => by have := hcov q hqp hq79 hqd; simp at this)
      rw [ArithmeticFunction.moebius_apply_prime hpr]; ring
  | p :: ps, r, s, hpr_ps, hpw, hr1, hrlt, hcov => by
    simp only [muLoop]
    have hp : p.Prime := (hpr_ps p (List.mem_cons_self ..)).1
    have hp79 : p < 79 := (hpr_ps p (List.mem_cons_self ..)).2
    have hps_pr : ∀ q ∈ ps, q.Prime ∧ q < 79 := fun q hq => hpr_ps q (List.mem_cons_of_mem _ hq)
    have hpw' : ps.Pairwise (· < ·) := (List.pairwise_cons.mp hpw).2
    have hgt : ∀ q ∈ ps, p < q := (List.pairwise_cons.mp hpw).1
    split_ifs with hpp h1 hmod1 hmod2
    · subst h1; simp
    · have hpr : r.Prime := prime_of_lt_sq_and_no_small_dvd (B := p) (by omega) hpp
        (fun q hqp hqp_lt hqd => by
          have hmem := hcov q hqp (by omega) hqd
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · omega
          · have := hgt q hmem'; omega)
      rw [ArithmeticFunction.moebius_apply_prime hpr]; ring
    · have hpdvd : p ∣ r := Nat.dvd_of_mod_eq_zero hmod1
      have hqdvd : p ∣ r / p := Nat.dvd_of_mod_eq_zero hmod2
      have hppdvd : p * p ∣ r := by
        obtain ⟨k, hk⟩ := hqdvd
        refine ⟨k, ?_⟩
        have h1 := Nat.mul_div_cancel' hpdvd
        rw [← h1, hk]; ring
      have hnsq : ¬ Squarefree r := by
        intro hsq
        have hunit := hsq p hppdvd
        exact hp.ne_one (Nat.isUnit_iff.mp hunit)
      have hμ0 : μ r = 0 := by unfold ArithmeticFunction.moebius; simp [hnsq]
      simp [hμ0]
    · have hpdvd : p ∣ r := Nat.dvd_of_mod_eq_zero hmod1
      have hqndvd : ¬ p ∣ r / p := fun h => hmod2 (Nat.mod_eq_zero_of_dvd h)
      have hq1 : 1 ≤ r / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpdvd) hp.pos
      have hqlt : r / p < 79 * 79 := lt_of_le_of_lt (Nat.div_le_self r p) hrlt
      have hcov' : ∀ q : ℕ, q.Prime → q < 79 → q ∣ r / p → q ∈ ps := by
        intro q hqp hq79 hqd
        have hqr : q ∣ r := hqd.trans (Nat.div_dvd_of_dvd hpdvd)
        have hmem := hcov q hqp hq79 hqr
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact absurd hqd hqndvd
        · exact hmem'
      rw [muLoop_sound ps (r / p) (-s) hps_pr hpw' hq1 hqlt hcov']
      have hcop : Nat.Coprime p (r / p) := hp.coprime_iff_not_dvd.mpr hqndvd
      have hmul : r = p * (r / p) := (Nat.mul_div_cancel' hpdvd).symm
      conv_rhs => rw [hmul]
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
          ArithmeticFunction.moebius_apply_prime hp]
      ring
    · have hpndvd : ¬ p ∣ r := fun h => hmod1 (Nat.mod_eq_zero_of_dvd h)
      have hcov' : ∀ q : ℕ, q.Prime → q < 79 → q ∣ r → q ∈ ps := by
        intro q hqp hq79 hqd
        have hmem := hcov q hqp hq79 hqd
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact absurd hqd hpndvd
        · exact hmem'
      exact muLoop_sound ps r s hps_pr hpw' hr1 hrlt hcov'

private lemma smallPrimes_prime : ∀ p ∈ smallPrimes, p.Prime ∧ p < 79 := by decide

private lemma smallPrimes_pairwise : smallPrimes.Pairwise (· < ·) := by decide

private lemma smallPrimes_cov : ∀ q : ℕ, q < 79 → q.Prime → q ∈ smallPrimes := by decide

private lemma muFast_eq {n : ℕ} (hn1 : 1 ≤ n) (hnlt : n < 79 * 79) :
    muFast n = (μ n : ℤ) := by
  have h := muLoop_sound smallPrimes n 1 smallPrimes_prime smallPrimes_pairwise hn1 hnlt
    (fun q hqp hq79 _ => smallPrimes_cov q hq79 hqp)
  simpa [muFast] using h

/-! ### Part 3: Fixed-point interval sweeper at scale `10^9` -/

private def scale : ℕ := 1000000000

private def blockLimit (n : ℕ) : ℤ :=
  if n < 33 then 2000000000
  else if n ≤ 40 then 50800000
  else if n ≤ 60 then 40000000
  else if n ≤ 89 then 36000000
  else if n ≤ 96 then 41480000
  else if n ≤ 200 then 35200000
  else if n ≤ 350 then 31600000
  else if n ≤ 600 then 20000000
  else 18000000

private def stepBound (n : ℕ) (lo hi : ℤ) : ℤ × ℤ :=
  let q : ℤ := (scale / n : ℕ)
  let m : ℤ := muFast n
  if m = 1 then (lo + q, hi + q + 1)
  else if m = -1 then (lo - q - 1, hi - q)
  else (lo, hi)

private def checkSweep : ℕ → ℕ → ℤ → ℤ → Bool
  | 0, _, _, _ => true
  | k + 1, n, lo, hi =>
    let p := stepBound n lo hi
    let lim := blockLimit n
    if -lim ≤ p.1 ∧ p.2 ≤ lim then
      checkSweep k (n + 1) p.1 p.2
    else
      false

private lemma stepBound_sound {n : ℕ} {lo hi : ℤ} (hn1 : 1 ≤ n) (hnlt : n < 79 * 79)
    (hlo : (lo : ℝ) / scale ≤ mNat (n - 1))
    (hhi : mNat (n - 1) ≤ (hi : ℝ) / scale) :
    ((stepBound n lo hi).1 : ℝ) / scale ≤ mNat n ∧
    mNat n ≤ ((stepBound n lo hi).2 : ℝ) / scale := by
  have hSpos : (0 : ℝ) < (scale : ℝ) := by norm_num [scale]
  have hn0 : 0 < n := hn1
  have hnr : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn0
  have hrec : mNat n = mNat (n - 1) + (μ n : ℝ) / n := by
    have heq : n = (n - 1) + 1 := (Nat.sub_add_cancel hn1).symm
    conv_lhs => rw [heq]
    rw [mNat_succ, ← heq]
  have hq_lo : ((scale / n : ℕ) : ℝ) / scale ≤ 1 / (n : ℝ) := by
    rw [div_le_div_iff₀ hSpos hnr, one_mul]
    have hmul : (scale / n) * n ≤ scale := Nat.div_mul_le_self scale n
    exact_mod_cast hmul
  have hq_hi : (1 : ℝ) / (n : ℝ) ≤ (((scale / n : ℕ) : ℝ) + 1) / scale := by
    rw [div_le_div_iff₀ hnr hSpos, one_mul]
    have hlt : scale < (scale / n + 1) * n := by
      have hdm := Nat.div_add_mod scale n
      have hmod := Nat.mod_lt scale hn0
      nlinarith
    have hle : (scale : ℝ) ≤ ((scale / n + 1 : ℕ) : ℝ) * n := by
      exact_mod_cast hlt.le
    push_cast at hle
    linarith
  have hμ_eq : muFast n = (μ n : ℤ) := muFast_eq hn1 hnlt
  have hμ_cases : μ n = 1 ∨ μ n = -1 ∨ μ n = 0 := by
    by_cases hsq : Squarefree n
    · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
      rcases Nat.even_or_odd (ArithmeticFunction.cardFactors n) with ⟨k, hk⟩ | ⟨k, hk⟩
      · left; rw [hk, ← two_mul, pow_mul]; norm_num
      · right; left; rw [hk, pow_add, pow_mul]; norm_num
    · right; right; unfold ArithmeticFunction.moebius; simp [hsq]
  unfold stepBound
  rw [hμ_eq]
  rcases hμ_cases with h1 | hneg | h0
  · simp only [h1, ↓reduceIte, Int.cast_add, Int.cast_natCast, Int.cast_one]
    rw [hrec, h1]; push_cast
    constructor
    · calc ((lo : ℝ) + ((scale / n : ℕ) : ℝ)) / scale
          = (lo : ℝ) / scale + ((scale / n : ℕ) : ℝ) / scale := by ring
        _ ≤ mNat (n - 1) + 1 / (n : ℝ) := add_le_add hlo hq_lo
    · calc mNat (n - 1) + 1 / (n : ℝ)
          ≤ (hi : ℝ) / scale + (((scale / n : ℕ) : ℝ) + 1) / scale := add_le_add hhi hq_hi
        _ = ((hi : ℝ) + ((scale / n : ℕ) : ℝ) + 1) / scale := by ring
  · simp only [hneg, show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte, Int.cast_sub, Int.cast_natCast,
      Int.cast_one]
    rw [hrec, hneg]; push_cast
    constructor
    · calc ((lo : ℝ) - ((scale / n : ℕ) : ℝ) - 1) / scale
          = (lo : ℝ) / scale - (((scale / n : ℕ) : ℝ) + 1) / scale := by ring
        _ ≤ mNat (n - 1) - 1 / (n : ℝ) := sub_le_sub hlo hq_hi
        _ = mNat (n - 1) + (-1 : ℝ) / (n : ℝ) := by ring
    · calc mNat (n - 1) + (-1 : ℝ) / (n : ℝ)
          = mNat (n - 1) - 1 / (n : ℝ) := by ring
        _ ≤ (hi : ℝ) / scale - ((scale / n : ℕ) : ℝ) / scale := sub_le_sub hhi hq_lo
        _ = ((hi : ℝ) - ((scale / n : ℕ) : ℝ)) / scale := by ring
  · simp only [h0, show (0 : ℤ) ≠ 1 by decide, show (0 : ℤ) ≠ -1 by decide, ↓reduceIte]
    rw [hrec, h0]; simp [hlo, hhi]

private lemma checkSweep_sound : ∀ (k n : ℕ) (lo hi : ℤ),
    1 ≤ n →
    n + k ≤ 79 * 79 →
    (lo : ℝ) / scale ≤ mNat (n - 1) →
    mNat (n - 1) ≤ (hi : ℝ) / scale →
    checkSweep k n lo hi = true →
    ∀ j, n ≤ j → j < n + k → |mNat j| ≤ (blockLimit j : ℝ) / scale
  | 0, _, _, _, _, _, _, _, _, _, hnj, hlt => by omega
  | k + 1, n, lo, hi, hn1, hbk, hlo, hhi, hchk, j, hnj, hlt => by
    simp only [checkSweep] at hchk
    split_ifs at hchk with hcur
    · have hSpos : (0 : ℝ) < (scale : ℝ) := by norm_num [scale]
      have hstep := stepBound_sound hn1 (by omega) hlo hhi
      by_cases hjn : j = n
      · subst hjn
        rw [abs_le]
        constructor
        · calc -((blockLimit j : ℝ) / scale)
              = ((-(blockLimit j) : ℤ) : ℝ) / scale := by push_cast; ring
            _ ≤ ((stepBound j lo hi).1 : ℝ) / scale :=
                div_le_div_of_nonneg_right (by exact_mod_cast hcur.1) hSpos.le
            _ ≤ mNat j := hstep.1
        · calc mNat j ≤ ((stepBound j lo hi).2 : ℝ) / scale := hstep.2
            _ ≤ (blockLimit j : ℝ) / scale :=
                div_le_div_of_nonneg_right (by exact_mod_cast hcur.2) hSpos.le
      · exact checkSweep_sound k (n + 1) (stepBound n lo hi).1 (stepBound n lo hi).2
          (by omega) (by omega) (by simpa using hstep.1) (by simpa using hstep.2)
          hchk j (by omega) (by omega)

private lemma checkSweep_6000 : checkSweep 6000 1 0 0 = true := by decide +kernel

private lemma abs_mNat_le_blockLimit {N : ℕ} (hN1 : 1 ≤ N) (hN6000 : N ≤ 6000) :
    |mNat N| ≤ (blockLimit N : ℝ) / scale := by
  refine checkSweep_sound 6000 1 0 0 (by omega) (by norm_num) ?_ ?_ checkSweep_6000 N hN1 (by omega)
  · simp [mNat_zero]
  · simp [mNat_zero]

private def sumAbsMLoop : ℕ → ℕ → ℤ → ℕ → ℕ
  | 0, _, _, acc => acc
  | k + 1, n, curM, acc =>
    let curM' := curM + muFast n
    sumAbsMLoop k (n + 1) curM' (acc + curM'.natAbs)

private lemma sumAbsMLoop_sound : ∀ (k n : ℕ) (curM : ℤ) (acc : ℕ),
    1 ≤ n →
    n + k ≤ 79 * 79 →
    curM = ∑ j ∈ Finset.Icc 1 (n - 1), (μ j : ℤ) →
    (sumAbsMLoop k n curM acc : ℝ) =
      (acc : ℝ) + ∑ j ∈ Finset.Icc n (n + k - 1), |∑ i ∈ Finset.Icc 1 j, (μ i : ℝ)|
  | 0, n, _, acc, hn1, _, _ => by
    have hempty : Finset.Icc n (n - 1) = ∅ := by
      ext j; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    simp [sumAbsMLoop, hempty]
  | k + 1, n, curM, acc, hn1, hbk, hM => by
    simp only [sumAbsMLoop]
    have hcurM' : curM + muFast n = ∑ j ∈ Finset.Icc 1 n, (μ j : ℤ) := by
      rw [hM, muFast_eq hn1 (by omega)]
      have hIcc : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      ring
    have hIH := sumAbsMLoop_sound k (n + 1) (curM + muFast n) (acc + (curM + muFast n).natAbs)
      (by omega) (by omega) (by simpa using hcurM')
    rw [hIH]
    have hnatAbs : ((curM + muFast n).natAbs : ℝ) = |∑ i ∈ Finset.Icc 1 n, (μ i : ℝ)| := by
      rw [hcurM']
      have hcast : ((∑ j ∈ Finset.Icc 1 n, (μ j : ℤ) : ℤ) : ℝ) =
          ∑ i ∈ Finset.Icc 1 n, (μ i : ℝ) := by push_cast; rfl
      rw [← hcast, ← Int.cast_abs, Int.abs_eq_natAbs]
      rfl
    have hsplit :
        Finset.Icc n (n + (k + 1) - 1) = insert n (Finset.Icc (n + 1) (n + 1 + k - 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    push_cast
    rw [hnatAbs]
    ring

private lemma sumAbsMLoop_684 : sumAbsMLoop 684 1 0 0 = 2232 := by decide +kernel

/-- **Exact finite sum of $|M(k)|$ up to $684$.** The summatory Möbius function
$M(k) = \sum_{1 \le n \le k} \mu(n)$ satisfies $\sum_{k=1}^{684} |M(k)| = 2232$. -/
public theorem sum_abs_mertensSum_684 :
    ∑ k ∈ Finset.Icc 1 684, |∑ n ∈ Finset.Icc 1 k, (μ n : ℝ)| = 2232 := by
  have h := sumAbsMLoop_sound 684 1 0 0 (by omega) (by norm_num) (by simp)
  rw [sumAbsMLoop_684] at h
  norm_num at h
  linarith

/-! ### Part 4: Elementary upper bounds on `log(B + 1)` and assembly on `[33, 6000]` -/

private lemma log_one_add_le_cubic {t : ℝ} (ht : 0 ≤ t) :
    Real.log (1 + t) ≤ t - t ^ 2 / 2 + t ^ 3 / 3 := by
  let f : ℝ → ℝ := fun u => u - u ^ 2 / 2 + u ^ 3 / 3 - Real.log (1 + u)
  have hf_deriv : ∀ u ∈ Set.Ici (0 : ℝ),
      HasDerivAt f (1 - u + u ^ 2 - (1 + u)⁻¹) u := by
    intro u hu
    have hu1 : (1 : ℝ) + u ≠ 0 := by linarith [Set.mem_Ici.mp hu]
    have hpoly : HasDerivAt (fun v : ℝ => v - v ^ 2 / 2 + v ^ 3 / 3) (1 - u + u ^ 2) u := by
      have h1 : HasDerivAt (fun v : ℝ => v) 1 u := hasDerivAt_id u
      have h2 : HasDerivAt (fun v : ℝ => v ^ 2 / 2) u u := by
        convert ((hasDerivAt_pow 2 u).div_const (2 : ℝ)) using 1
        simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
      have h3 : HasDerivAt (fun v : ℝ => v ^ 3 / 3) (u ^ 2) u := by
        convert ((hasDerivAt_pow 3 u).div_const (3 : ℝ)) using 1
        simp only [Nat.cast_ofNat, Nat.reduceSub]; ring
      exact (h1.sub h2).add h3
    have hlog : HasDerivAt (fun v : ℝ => Real.log (1 + v)) ((1 + u)⁻¹) u := by
      have := ((hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id u)).log hu1
      simpa using this
    exact hpoly.sub hlog
  have hmono : MonotoneOn f (Set.Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun u hu => (hf_deriv u hu).continuousAt.continuousWithinAt
    · exact fun u hu => (hf_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu0 : 0 ≤ u := interior_subset hu
      have hu1 : 0 < 1 + u := by linarith
      rw [(hf_deriv u hu0).deriv]
      have hiden : 1 - u + u ^ 2 - (1 + u)⁻¹ = u ^ 3 / (1 + u) := by
        field_simp; ring
      rw [hiden]
      positivity
  have h0le := hmono (Set.mem_Ici.mpr (le_refl (0 : ℝ))) ht ht
  simp only [f, add_zero, Real.log_one, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div] at h0le
  linarith

private lemma log_three_div_two_lt : Real.log (3 / 2 : ℝ) < 0.4067 := by
  have hsplit : (3 / 2 : ℝ) = (1 + 1 / 4) * (1 + 1 / 5) := by norm_num
  rw [hsplit, Real.log_mul (by norm_num) (by norm_num)]
  have h1 := log_one_add_le_cubic (t := 1 / 4) (by norm_num)
  have h2 := log_one_add_le_cubic (t := 1 / 5) (by norm_num)
  linarith

private lemma log_41_lt : Real.log 41 < 3.715 := by
  have hsplit : (41 : ℝ) = (2 : ℝ) ^ 5 * (1 + 9 / 32) := by norm_num
  rw [hsplit, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  have h2 := Real.log_two_lt_d9
  have h3 := log_one_add_le_cubic (t := 9 / 32) (by norm_num)
  push_cast
  linarith

private lemma log_61_lt : Real.log 61 < 4.2 := by
  have h1 : Real.log (61 : ℝ) < Real.log ((2 : ℝ) ^ 6) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h1
  push_cast at h1
  linarith [Real.log_two_lt_d9]

private lemma log_90_lt : Real.log 90 < 4.9 := by
  have h1 : Real.log (90 : ℝ) < Real.log ((2 : ℝ) ^ 7) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h1
  push_cast at h1
  linarith [Real.log_two_lt_d9]

private lemma log_97_lt : Real.log 97 < 4.577 := by
  have hsplit : (97 : ℝ) = ((2 : ℝ) ^ 6 * (3 / 2 : ℝ)) * (1 + 1 / 96) := by norm_num
  rw [hsplit, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  have h2 := Real.log_two_lt_d9
  have h3 := log_three_div_two_lt
  have h4 := log_one_add_le_cubic (t := 1 / 96) (by norm_num)
  push_cast
  linarith

private lemma log_201_lt : Real.log 201 < 5.32 := by
  have hsplit : (201 : ℝ) = ((2 : ℝ) ^ 7 * (3 / 2 : ℝ)) * (1 + 9 / 192) := by norm_num
  rw [hsplit, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  have h2 := Real.log_two_lt_d9
  have h3 := log_three_div_two_lt
  have h4 := log_one_add_le_cubic (t := 9 / 192) (by norm_num)
  push_cast
  linarith

private lemma log_351_lt : Real.log 351 < 5.96 := by
  have hle : Real.log (351 : ℝ) ≤ Real.log ((2 : ℝ) ^ 8 * (3 / 2 : ℝ)) :=
    Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow] at hle
  push_cast at hle
  linarith [Real.log_two_lt_d9, log_three_div_two_lt]

private lemma log_601_lt : Real.log 601 < 7 := by
  have h1 : Real.log (601 : ℝ) < Real.log ((2 : ℝ) ^ 10) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h1
  push_cast at h1
  linarith [Real.log_two_lt_d9]

private lemma log_6001_lt : Real.log 6001 < 9.1 := by
  have h1 : Real.log (6001 : ℝ) < Real.log ((2 : ℝ) ^ 13) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h1
  push_cast at h1
  linarith [Real.log_two_lt_d9]

/-- **Kernel-verified explicit bound on $\sum_{n \le x} \mu(n)/n$ for $33 \le x \le 6000$.**
For every real number $x$ with $33 \le x \le 6000$,
$$\left|\sum_{1 \le n \le \lfloor x \rfloor} \frac{\mu(n)}{n}\right| < \frac{0.19}{\log x}.$$ -/
public theorem moebius_div_bound_part_a_small {x : ℝ} (hx33 : 33 ≤ x) (hx6000 : x ≤ 6000) :
    |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (μ n : ℝ) / n| < (0.19 : ℝ) / Real.log x := by
  set N : ℕ := ⌊x⌋₊
  have hN33 : 33 ≤ N := Nat.le_floor (by exact_mod_cast hx33)
  have hN6000 : N ≤ 6000 := Nat.floor_le_of_le (by exact_mod_cast hx6000)
  have hxpos : 0 < x := by linarith
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hxlt : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
  have hbm : |mNat N| ≤ (blockLimit N : ℝ) / scale := abs_mNat_le_blockLimit (by omega) hN6000
  rw [lt_div_iff₀ hlog_pos]
  change |mNat N| * Real.log x < 0.19
  have hStep : ∀ (B : ℕ) (L : ℝ) (hNB : N ≤ B) (hlogB : Real.log ((B : ℝ) + 1) < L)
      (hprod : (blockLimit N : ℝ) / scale * L < 0.19),
      |mNat N| * Real.log x < 0.19 := by
    intro B L hNB hlogB hprod
    have hlogx : Real.log x < L := by
      have hNB' : (N : ℝ) + 1 ≤ (B : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hNB 1
      exact (Real.log_lt_log hxpos (lt_of_lt_of_le hxlt hNB')).trans hlogB
    have hLpos : 0 < L := lt_trans hlog_pos hlogx
    have hlim_nn : 0 ≤ (blockLimit N : ℝ) / scale := le_trans (abs_nonneg _) hbm
    calc |mNat N| * Real.log x
        ≤ ((blockLimit N : ℝ) / scale) * Real.log x :=
          mul_le_mul_of_nonneg_right hbm hlog_pos.le
      _ ≤ ((blockLimit N : ℝ) / scale) * L :=
          mul_le_mul_of_nonneg_left hlogx.le hlim_nn
      _ < 0.19 := hprod
  by_cases h40 : N ≤ 40
  · refine hStep 40 3.715 h40 (by convert log_41_lt using 2; norm_num) ?_
    have : blockLimit N = 50800000 := by unfold blockLimit; omega
    rw [this]; norm_num [scale]
  · by_cases h60 : N ≤ 60
    · refine hStep 60 4.2 h60 (by convert log_61_lt using 2; norm_num) ?_
      have : blockLimit N = 40000000 := by unfold blockLimit; omega
      rw [this]; norm_num [scale]
    · by_cases h89 : N ≤ 89
      · refine hStep 89 4.9 h89 (by convert log_90_lt using 2; norm_num) ?_
        have : blockLimit N = 36000000 := by unfold blockLimit; omega
        rw [this]; norm_num [scale]
      · by_cases h96 : N ≤ 96
        · refine hStep 96 4.577 h96 (by convert log_97_lt using 2; norm_num) ?_
          have : blockLimit N = 41480000 := by unfold blockLimit; omega
          rw [this]; norm_num [scale]
        · by_cases h200 : N ≤ 200
          · refine hStep 200 5.32 h200 (by convert log_201_lt using 2; norm_num) ?_
            have : blockLimit N = 35200000 := by unfold blockLimit; omega
            rw [this]; norm_num [scale]
          · by_cases h350 : N ≤ 350
            · refine hStep 350 5.96 h350 (by convert log_351_lt using 2; norm_num) ?_
              have : blockLimit N = 31600000 := by unfold blockLimit; omega
              rw [this]; norm_num [scale]
            · by_cases h600 : N ≤ 600
              · refine hStep 600 7 h600 (by convert log_601_lt using 2; norm_num) ?_
                have : blockLimit N = 20000000 := by unfold blockLimit; omega
                rw [this]; norm_num [scale]
              · refine hStep 6000 9.1 hN6000 (by convert log_6001_lt using 2; norm_num) ?_
                have : blockLimit N = 18000000 := by unfold blockLimit; omega
                rw [this]; norm_num [scale]


end MetaMathlibExt.BalazardBordelles
