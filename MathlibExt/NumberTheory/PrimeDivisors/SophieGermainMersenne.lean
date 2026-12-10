/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# Test the least possible Mersenne prime factor at a Sophie Germain exponent

## References

* [PrimePages, *Mersenne Primes: History, Theorems and Lists*](https://t5k.org/mersenne/index.html), §2, Theorem Four.
-/

namespace Nat

/-- **Euler's Sophie Germain factor test.** If $p$ is prime and $p\equiv3\pmod4$, then
$2p+1$ divides $2^p-1$ if and only if $2p+1$ is prime. For $p>3$ this gives a proper divisor
whenever $2p+1$ is prime.

Source: [PrimePages, *Mersenne Primes: History, Theorems and Lists*](https://t5k.org/mersenne/index.html),
§2, Theorem Four. The proper-divisor conclusion is derived here from $2p+1<2^p-1$ for $p>3$. -/
public theorem sophie_germain_factor_of_mersenne {p : ℕ} (hp : p.Prime) (h4 : p % 4 = 3) :
    (2 * p + 1 ∣ mersenne p ↔ (2 * p + 1).Prime) ∧
    (3 < p → (2 * p + 1).Prime → ¬(mersenne p).Prime) := by
  have hpos := hp.pos
  have : Fact p.Prime := ⟨hp⟩
  have H : 2 * p + 1 ∣ mersenne p ↔ (2 * p + 1).Prime := by
    constructor
    · intro hd
      let q := (2*p+1).minFac
      have hq : q.Prime := minFac_prime (by omega)
      have : Fact q.Prime := ⟨hq⟩
      have hqd : q ∣ 2*p+1 := minFac_dvd _
      have hm := (ZMod.natCast_eq_zero_iff ..).mpr (hqd.trans hd)
      have hpow := congrArg (fun a : ℕ ↦ (a : ZMod q)) (succ_mersenne p)
      have ho : orderOf (2 : ZMod q) = p := orderOf_eq_prime
        (by simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat, hm, zero_add]
              using hpow.symm) (by intro h; exact one_ne_zero (by linear_combination h))
      have hn : q ≠ 2 := by intro he; rw [he] at hqd; omega
      have hv := ZMod.orderOf_dvd_card_sub_one (Ring.two_ne_zero (R := ZMod q) (by
        rw [ZMod.ringChar_zmod_n]; exact hn))
      rw [ho] at hv
      have hlt : p < q := by have := Nat.le_of_dvd (Nat.sub_pos_of_lt hq.one_lt) hv; omega
      obtain ⟨k,hk⟩ := hqd
      have hk1 : k = 1 := by
        by_contra! hk1; have h2 : 2 ≤ k := by by_contra! h; interval_cases k <;> omega
        nlinarith [Nat.mul_le_mul_left q h2]
      rw [hk1,mul_one] at hk; exact hk ▸ hq
    · intro hq
      have : Fact (2*p+1).Prime := ⟨hq⟩
      have hq8 : (2*p+1)%8 = 7 := by omega
      have hs := (ZMod.exists_sq_eq_two_iff (p := 2*p+1) (by omega)).mpr (.inr hq8)
      have hn : (2 : ZMod (2*p+1)) ≠ 0 := Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; omega)
      have he := (ZMod.euler_criterion _ hn).mp hs
      rw [show (2*p+1)/2 = p by omega] at he
      apply (ZMod.natCast_eq_zero_iff ..).mp
      have hpow := congrArg (fun n : ℕ ↦ (n : ZMod (2*p+1))) (succ_mersenne p)
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, he] at hpow
      exact add_left_injective 1 (by simpa [add_comm] using hpow)
  refine ⟨H, fun h3 hq hprime ↦ ?_⟩
  have small (n : ℕ) : 2*(n+4)+2 < 2^(n+4) := by
    induction n with
    | zero => decide
    | succ n ih => rw [show n+1+4 = (n+4)+1 by omega, pow_succ]; omega
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 4 ≤ p by omega)
  have hlt : 2*p+1 < mersenne p := by have h := small k; rw [mersenne]; rw [hk,add_comm 4 k]; omega
  exact ((Nat.dvd_prime hprime).mp (H.mpr hq)).elim (by omega) (by omega)

end Nat
