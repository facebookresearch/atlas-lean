/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Set.Insert
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Primorial
import MathlibExt.NumberTheory.PrimeCounting.ChebyshevThetaLowerBound

/-!
# Schatunowsky's theorem and Iwata's generalization

A prime whose square lies below `a` must divide `a` if every integer strictly
between `1` and `a` coprime to `a` is prime. A lower bound for the product of these primes
reduces the classification of such `a ≥ 2` to a finite check. More generally, for each natural
number `ℓ`, only finitely many `a` satisfy the following condition: every natural number strictly
between `1` and `a` coprime to `a` has at most `ℓ` prime factors counted with multiplicity. The Lean
statement includes the vacuous cases `a = 0, 1` and allows `ℓ = 0`.

## References

* Hirofumi Nakai, Ken Sasaki and Konoka Yoshida, *Schatunowsky-type Theorems for Imaginary
  Quadratic Integer Rings of Class Number One*, INTEGERS 26 (2026), Article A110, p. 2,
  Theorems 1 and 2. https://math.colgate.edu/~integers/aa110/aa110.pdf
* H. Iwata, *On Bonse's theorem*, Math. Rep. Toyama Univ. 7 (1984), pp. 115–117,
  the source of Theorem 2 as cited by Nakai, Sasaki and Yoshida.
* For the primorial bound, the proof uses `MetaMathlibExt.chebyshev_theta_gt_one_third`
  in `MathlibExt.NumberTheory.PrimeCounting.ChebyshevThetaLowerBound`.
-/

namespace MetaMathlibExt

/-- For `n ≥ 7`, the product of the primes up to `n` exceeds the next square. -/
private theorem succ_sq_lt_primorial (n : ℕ) (hn : 7 ≤ n) : (n + 1) ^ 2 < primorial n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hsmall : n < 14
    · calc
        (n + 1) ^ 2 ≤ 14 ^ 2 := Nat.pow_le_pow_left (by omega) _
        _ < primorial 7 := by decide
        _ ≤ primorial n := primorial_mono hn
    let m := n / 2
    have hm : 7 ≤ m := by dsimp [m]; omega
    obtain ⟨p, hp, hmp, hpm⟩ := Nat.bertrand m (by omega)
    have hpn : p ≤ n := by dsimp [m] at hpm; omega
    have hcop : p.Coprime (primorial m) :=
      hp.coprime_iff_not_dvd.mpr fun h => hmp.not_ge (hp.dvd_primorial_iff.mp h)
    have hdvd := hcop.mul_dvd_of_dvd_of_dvd (hp.dvd_primorial_iff.mpr hpn)
      (primorial_dvd_primorial (m := m) (by omega : m ≤ n))
    calc
      (n + 1) ^ 2 ≤ (2 * (m + 1)) ^ 2 := Nat.pow_le_pow_left (by dsimp [m]; omega) _
      _ = 4 * (m + 1) ^ 2 := by ring
      _ < 4 * primorial m := Nat.mul_lt_mul_of_pos_left (ih m (by omega) hm) (by decide)
      _ ≤ p * primorial m := Nat.mul_le_mul_right _ (by omega)
      _ ≤ primorial n := Nat.le_of_dvd (primorial_pos n) hdvd

private theorem lt_fifty_of_coprimes_prime {a : ℕ}
    (ha : ∀ b : ℕ, 1 < b → b < a → a.Coprime b → b.Prime) : a < 50 := by
  by_contra! hlarge
  let n := (a - 1).sqrt
  have hn : 7 ≤ n := Nat.le_sqrt'.mpr (by omega)
  have hdvd : primorial n ∣ a := by
    rw [primorial_eq_prod_primesLE]
    refine Finset.prod_primes_dvd a (fun _ hp => (Nat.prime_of_mem_primesLE hp).prime) ?_
    intro p hp
    obtain ⟨hpn, hprime⟩ := Nat.mem_primesLE.mp hp
    by_contra h
    have hsquare : p ^ 2 ≤ a - 1 := Nat.le_sqrt'.mp hpn
    exact Nat.Prime.not_prime_pow (by decide : 2 ≤ 2)
      (ha (p ^ 2) (one_lt_pow₀ hprime.one_lt (by decide)) (by omega)
        (hprime.coprime_pow_of_not_dvd h))
  have hlower := succ_sq_lt_primorial n hn
  have hupper : a - 1 < (n + 1) ^ 2 := Nat.lt_succ_sqrt' _
  have := Nat.le_of_dvd (by omega : 0 < a) hdvd
  omega

/-- **Schatunowsky's theorem.** The natural numbers `a ≥ 2` for which every integer strictly
between `1` and `a` coprime to `a` is prime are exactly `2, 3, 4, 6, 8, 12, 18, 24, 30`.

Source: Hirofumi Nakai, Ken Sasaki and Konoka Yoshida, *Schatunowsky-type Theorems for Imaginary
Quadratic Integer Rings of Class Number One*, INTEGERS 26 (2026), Article A110, Theorem 1,
quoting Schatunowsky (`integers-2026-A110-thm-1`). -/
public theorem nat_schatunowsky :
    {a : ℕ | 2 ≤ a ∧ ∀ b : ℕ, 1 < b → b < a → Nat.Coprime a b → b.Prime} =
      {2, 3, 4, 6, 8, 12, 18, 24, 30} := by
  ext a
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  by_cases h : a < 50
  · rw [show (∀ b : ℕ, 1 < b → b < a → a.Coprime b → b.Prime) ↔
        (∀ b < a, 1 < b → a.Coprime b → b.Prime) from forall_congr' fun _ => ⟨flip, flip⟩]
    decide +revert
  · constructor
    · rintro ⟨_, ha⟩
      exact (h (lt_fifty_of_coprimes_prime ha)).elim
    · omega

-- Exponential growth of the primorial dominates any fixed power of the next index.
private theorem pow_lt_primorial_pred_eventually (k : ℕ) :
    ∃ N : ℕ, ∀ p : ℕ, N ≤ p → p ^ k < primorial (p - 1) := by
  have hsmall : ∀ᶠ x : ℝ in Filter.atTop, (k : ℝ) * Real.log x < x / 6 := by
    filter_upwards [(Real.isLittleO_log_id_atTop.const_mul_left (k : ℝ)).bound
      (show (0 : ℝ) < 1 / 12 by norm_num), Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx₁
    have hx₀ : 0 ≤ x := by linarith
    simp only [Real.norm_eq_abs, id_eq, abs_of_nonneg hx₀] at hx
    linarith [le_abs_self ((k : ℝ) * Real.log x)]
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hsmall
  obtain ⟨N, hN⟩ := exists_nat_ge (max M 4)
  refine ⟨N, fun p hp => ?_⟩
  have hx : max M 4 ≤ (p : ℝ) := hN.trans (by exact_mod_cast hp)
  have hp₄ : (4 : ℝ) ≤ p := (le_max_right M 4).trans hx
  have hp₁ : 1 ≤ p := by exact_mod_cast (show (1 : ℝ) ≤ p by linarith)
  have hprev : (↑(p - 1) : ℝ) = p - 1 := by simp [Nat.cast_sub hp₁]
  have hprim := chebyshev_theta_gt_one_third (↑(p - 1)) (by rw [hprev]; linarith)
  rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast, hprev] at hprim
  have hlog : Real.log ((p : ℝ) ^ k) < Real.log (primorial (p - 1) : ℝ) := by
    rw [Real.log_pow]
    linarith [hM p ((le_max_left M 4).trans hx)]
  have hpow : 0 < (p : ℝ) ^ k := pow_pos (by linarith) _
  have hpos : (0 : ℝ) < primorial (p - 1) := by exact_mod_cast primorial_pos (p - 1)
  exact_mod_cast (Real.log_lt_log_iff hpow hpos).mp hlog

/-- **Iwata's generalization of Schatunowsky's theorem.** For every natural number $\ell$, there
are only finitely many natural numbers $a$ such that every natural number $b$ with $1 < b < a$
and $\gcd(a, b) = 1$ satisfies $\Omega(b) \le \ell$, where $\Omega(b)$ is the number of prime
factors of $b$ counted with multiplicity.

Source: Hirofumi Nakai, Ken Sasaki and Konoka Yoshida, *Schatunowsky-type Theorems for Imaginary
Quadratic Integer Rings of Class Number One*, INTEGERS 26 (2026), Article A110, Theorem 2,
quoting Iwata (`integers-2026-A110-thm-2`). `ℓ = 0` is included (trivially finite). -/
public theorem nat_iwata_finite (ℓ : ℕ) :
    {a : ℕ | ∀ b : ℕ, 1 < b → b < a → Nat.Coprime a b →
      ArithmeticFunction.cardFactors b ≤ ℓ}.Finite := by
  obtain ⟨N, hN⟩ := pow_lt_primorial_pred_eventually (ℓ + 1)
  refine (Set.finite_le_nat (N ^ (ℓ + 1))).subset fun a ha => ?_
  by_cases ha₀ : a = 0
  · simp [ha₀]
  have ha_pos : 0 < a := Nat.pos_of_ne_zero ha₀
  have hmissing : ∃ p : ℕ, p.Prime ∧ ¬p ∣ a := by
    obtain ⟨q, hq, hprime⟩ := Nat.exists_infinite_primes (a + 1)
    exact ⟨q, hprime, fun hd => (Nat.not_le_of_lt hq) (Nat.le_of_dvd ha_pos hd)⟩
  let p := Nat.find hmissing
  obtain ⟨hp, hpa⟩ := Nat.find_spec hmissing
  have hupper : a ≤ p ^ (ℓ + 1) := by
    by_contra! hlt
    have h := ha _ (one_lt_pow₀ hp.one_lt (by omega)) hlt
      (hp.coprime_pow_of_not_dvd hpa)
    rw [ArithmeticFunction.cardFactors_apply_prime_pow hp] at h
    omega
  have hdvd : primorial (p - 1) ∣ a := by
    rw [primorial_eq_prod_primesLE]
    refine Finset.prod_primes_dvd a (fun _ h => (Nat.prime_of_mem_primesLE h).prime) ?_
    intro q hq
    obtain ⟨hqp, hprime⟩ := Nat.mem_primesLE.mp hq
    by_contra h
    exact Nat.find_min hmissing (show q < p by have := hp.pos; omega) ⟨hprime, h⟩
  have hlt : p < N := by
    by_contra! hlarge
    exact (not_lt_of_ge (Nat.le_of_dvd ha_pos hdvd)) ((hN p hlarge).trans_le' hupper)
  exact hupper.trans (Nat.pow_le_pow_left hlt.le _)

end MetaMathlibExt
